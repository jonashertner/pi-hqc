#!/usr/bin/env bash
set -euo pipefail

BIN="${PIVAULT_BIN:-./pi-vault}"
TMPDIR_TEST="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_TEST"' EXIT

echo "==========================================================================="
echo "pi-vault End-to-End Triple-Hybrid CLI Verification & Timing Suite"
echo "Binary: $BIN"
echo "==========================================================================="

# 1. Key generation (Alice and Bob) + permission check
echo "[1/7] Generating Alice and Bob triple-hybrid keypairs..."
"$BIN" keygen -o "$TMPDIR_TEST/alice"
"$BIN" keygen -o "$TMPDIR_TEST/bob"

ALICE_SEC_PERM="$(stat -f '%Lp' "$TMPDIR_TEST/alice.sec" 2>/dev/null || stat -c '%a' "$TMPDIR_TEST/alice.sec")"
if [ "$ALICE_SEC_PERM" != "600" ]; then
    echo "FAIL: alice.sec permissions are $ALICE_SEC_PERM, expected 600"
    exit 1
fi
echo "  [PASS] alice.sec has strict 0600 permissions."

# 2. Empty file (0 bytes)
echo "[2/7] Testing 0-byte (empty) file encrypt/decrypt..."
: > "$TMPDIR_TEST/empty.bin"
"$BIN" encrypt -r "$TMPDIR_TEST/alice.pub" -i "$TMPDIR_TEST/empty.bin" -o "$TMPDIR_TEST/empty.pivault"
"$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/empty.pivault" -o "$TMPDIR_TEST/empty.restored"
cmp "$TMPDIR_TEST/empty.bin" "$TMPDIR_TEST/empty.restored"
echo "  [PASS] 0-byte file round-trip bit-identical."

# 3. 1-byte file
echo "[3/7] Testing 1-byte file encrypt/decrypt..."
printf '\x5a' > "$TMPDIR_TEST/one.bin"
"$BIN" encrypt -r "$TMPDIR_TEST/alice.pub" -i "$TMPDIR_TEST/one.bin" -o "$TMPDIR_TEST/one.pivault"
"$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/one.pivault" -o "$TMPDIR_TEST/one.restored"
cmp "$TMPDIR_TEST/one.bin" "$TMPDIR_TEST/one.restored"
echo "  [PASS] 1-byte file round-trip bit-identical."

# 4. Exact chunk-boundary file (65536 bytes) and chunk+1 (65537 bytes)
echo "[4/7] Testing exact 64 KiB and 64 KiB + 1 byte chunk boundary files..."
head -c 65536 /dev/urandom > "$TMPDIR_TEST/b64k.bin"
head -c 65537 /dev/urandom > "$TMPDIR_TEST/b64k1.bin"
"$BIN" encrypt -r "$TMPDIR_TEST/alice.pub" -i "$TMPDIR_TEST/b64k.bin"  -o "$TMPDIR_TEST/b64k.pivault"
"$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/b64k.pivault" -o "$TMPDIR_TEST/b64k.restored"
cmp "$TMPDIR_TEST/b64k.bin" "$TMPDIR_TEST/b64k.restored"
"$BIN" encrypt -r "$TMPDIR_TEST/alice.pub" -i "$TMPDIR_TEST/b64k1.bin" -o "$TMPDIR_TEST/b64k1.pivault"
"$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/b64k1.pivault" -o "$TMPDIR_TEST/b64k1.restored"
cmp "$TMPDIR_TEST/b64k1.bin" "$TMPDIR_TEST/b64k1.restored"
echo "  [PASS] Exact 65536 B and 65537 B boundary files bit-identical."

# 5. 10 MB random binary file + SHA-256 bit-exact match + wall-clock speed + inspect manifest
echo "[5/7] Testing 10 MiB (10,485,760 B) binary file + SHA-256 match + wall-clock timing..."
dd if=/dev/urandom of="$TMPDIR_TEST/big10m.bin" bs=1048576 count=10 status=none
SHA_ORIG="$(shasum -a 256 "$TMPDIR_TEST/big10m.bin" | awk '{print $1}')"

python3 - "$BIN" "$TMPDIR_TEST/alice.pub" "$TMPDIR_TEST/alice.sec" \
           "$TMPDIR_TEST/big10m.bin" "$TMPDIR_TEST/big10m.pivault" "$TMPDIR_TEST/big10m.restored" << 'PYEOF'
import subprocess, sys, time
bin_p, pub_p, sec_p, in_p, enc_p, out_p = sys.argv[1:7]

t0 = time.perf_counter()
subprocess.run([bin_p, "encrypt", "-r", pub_p, "-i", in_p, "-o", enc_p], check=True)
t1 = time.perf_counter()
subprocess.run([bin_p, "decrypt", "-k", sec_p, "-i", enc_p, "-o", out_p], check=True)
t2 = time.perf_counter()

enc_ms = (t1 - t0) * 1000.0
dec_ms = (t2 - t1) * 1000.0
mb = 10.0
print(f"  [TIMING] 10 MiB encrypt wall-clock: {enc_ms:.2f} ms ({mb / (t1 - t0):.1f} MiB/s)")
print(f"  [TIMING] 10 MiB decrypt wall-clock: {dec_ms:.2f} ms ({mb / (t2 - t1):.1f} MiB/s)")
PYEOF

SHA_REST="$(shasum -a 256 "$TMPDIR_TEST/big10m.restored" | awk '{print $1}')"
if [ "$SHA_ORIG" != "$SHA_REST" ]; then
    echo "FAIL: SHA-256 mismatch! orig=$SHA_ORIG restored=$SHA_REST"
    exit 1
fi
echo "  [PASS] 10 MiB SHA-256 exact match: $SHA_ORIG"

echo "[6/7] Inspecting quantum-safety manifest..."
"$BIN" inspect -i "$TMPDIR_TEST/big10m.pivault"

# 7. Adversarial rejection tests: wrong key, tampered header, tampered X25519/ML-KEM/pi-HQC ct,
#    tampered body, truncated stream, trailing garbage
echo "[7/7] Running adversarial rejection tests (wrong key, tampered KEM CTs, body, truncation, trailing data)..."

expect_fail() {
    local label="$1"
    shift
    if "$@" >/dev/null 2>&1; then
        echo "  [FAIL] Expected failure but command succeeded: $label"
        exit 1
    fi
    if [ -f "$TMPDIR_TEST/should_not_exist.out" ]; then
        echo "  [FAIL] Output file was not deleted after authentication failure: $label"
        exit 1
    fi
    echo "  [PASS] Rejected cleanly (and no partial output left): $label"
}

# Wrong key (Bob cannot decrypt Alice's file)
expect_fail "wrong secret key (Bob)" \
    "$BIN" decrypt -k "$TMPDIR_TEST/bob.sec" -i "$TMPDIR_TEST/b64k1.pivault" -o "$TMPDIR_TEST/should_not_exist.out"

python3 - "$TMPDIR_TEST/b64k1.pivault" "$TMPDIR_TEST" << 'PYEOF'
import sys
src, outdir = sys.argv[1], sys.argv[2]
raw = bytearray(open(src, "rb").read())

def write_flip(name, pos):
    b = bytearray(raw)
    b[pos] ^= 0x01
    open(f"{outdir}/{name}", "wb").write(b)

# Header salt flip (offset 50)
write_flip("tamper_salt.pivault", 50)
# X25519 CT flip (offset 80 + 5)
write_flip("tamper_x25519.pivault", 85)
# ML-KEM-1024 CT flip (offset 80 + 32 + 500)
write_flip("tamper_mlkem.pivault", 612)
# pi-HQC-256 CT flip (offset 80 + 32 + 1568 + 1000)
write_flip("tamper_pihqc.pivault", 2680)
# Chunk 0 ciphertext body flip (offset 19655 + 5 + 100)
write_flip("tamper_body.pivault", 19760)
# Truncate final chunk (keep only header + chunk 0)
chunk0_end = 19655 + 5 + 65536 + 16
open(f"{outdir}/tamper_trunc.pivault", "wb").write(raw[:chunk0_end])
# Append 1 trailing unauthenticated byte
open(f"{outdir}/tamper_trail.pivault", "wb").write(raw + b"\x00")
PYEOF

expect_fail "1-bit flip in header file_salt" \
    "$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/tamper_salt.pivault" -o "$TMPDIR_TEST/should_not_exist.out"
expect_fail "1-bit flip in X25519 ciphertext" \
    "$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/tamper_x25519.pivault" -o "$TMPDIR_TEST/should_not_exist.out"
expect_fail "1-bit flip in ML-KEM-1024 ciphertext" \
    "$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/tamper_mlkem.pivault" -o "$TMPDIR_TEST/should_not_exist.out"
expect_fail "1-bit flip in pi-HQC-256 ciphertext" \
    "$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/tamper_pihqc.pivault" -o "$TMPDIR_TEST/should_not_exist.out"
expect_fail "1-bit flip in encrypted payload body" \
    "$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/tamper_body.pivault" -o "$TMPDIR_TEST/should_not_exist.out"
expect_fail "truncated file (missing final chunk)" \
    "$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/tamper_trunc.pivault" -o "$TMPDIR_TEST/should_not_exist.out"
expect_fail "trailing unauthenticated garbage byte" \
    "$BIN" decrypt -k "$TMPDIR_TEST/alice.sec" -i "$TMPDIR_TEST/tamper_trail.pivault" -o "$TMPDIR_TEST/should_not_exist.out"

echo "==========================================================================="
echo "ALL pi-vault END-TO-END TESTS PASSED."
echo "==========================================================================="
