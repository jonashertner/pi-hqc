# `pi-HQC` Reference C11 Library & `pi-vault` Triple-Hybrid Quantum-Proof File Sealer

Standalone, portable, zero-external-dependency C11 reference implementation of **`pi-HQC-128`**, **`pi-HQC-192`**, and **`pi-HQC-256`** (locked bit-for-bit to `PI_HQC_SPEC.md`), paired with **`pi-vault`**, a runnable consumer/industry triple-hybrid file encryption CLI combining **`X25519 + ML-KEM-1024 (FIPS 203) + pi-HQC-256`**.

## 1. Repository Layout

```
pi-hqc-ref/
  Makefile                  Build system (-std=c11 -Wall -Wextra -Werror -O3)
  README.md                 This document (parameters, timings, test transcripts)
  include/
    pihqc.h                 Public C11 API for pi-HQC-128/192/256 + FIPS 202 Keccak
    pihqc_internal.h        Constant-time primitives, GF2X, and RM/RS internals
  src/
    keccak.c                Standalone FIPS 202 Keccak-f[1600] (SHAKE256, SHA3-256, SHA3-512)
    gf2x.c                  Constant-time F_2[X]/(X^n - 1) Karatsuba mul, Sendrier sampler, Lemire pi
    code_rm_rs.c            Constant-time GF(256), RS[n1,k] BM/Chien/Forney, RM(1,7)^5 FWHT ML
    pihqc.c                 SFO^notperp_m KEM with u-bound public coordinate permutation pi
    pivault.c               Triple-hybrid file sealer CLI (X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM)
  tests/
    test_pihqc.c            FIPS 202 KATs, coding stress tests, KEM/CCA tests, 6,000 weak-key trials, benchmarks
    test_pivault.sh         End-to-end pi-vault CLI verification (0 B to 10 MiB + 8 adversarial tamper tests)
```

`libpihqc.a` and `test_pihqc` have **zero external dependencies** (standard C11 + libc only, verified via `otool -L`). `pi-vault` links `libpihqc.a` together with OpenSSL 4.1.0 `libcrypto` for NIST FIPS 203 `ML-KEM-1024`, RFC 7748 `X25519`, and hardware-accelerated `AES-256-GCM`.

---

## 2. Exact Canonical Parameters (Locked to `PI_HQC_SPEC.md`)

| Parameter Set | NIST Level | `n` (Prime, `ord_n(2)=n-1`) | `n_1` | `k_rs` | `delta` | `m` | `n_code` | `w` | `w_r` | `w_e` | `W_det` | `\|ek\|` (B) | `\|dk\|` (B) | `\|ct\|` (B) | `\|ss\|` (B) |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`pi-HQC-128`** | L1 | `26947` | `28` | `16` | `6` | `5` | `17920` | `67` | `67` | `134` | `9112` | **`3,401`** | `3,465` | **`5,625`** | `32` |
| **`pi-HQC-192`** | L3 | `59083` | `48` | `24` | `12` | `5` | `30720` | `101` | `101` | `202` | `20604` | **`7,418`** | `7,482` | **`11,242`** | `32` |
| **`pi-HQC-256`** | L5 | `98869` | `70` | `32` | `19` | `5` | `44800` | `132` | `132` | `264` | `35112` | **`12,391`** | `12,455` | **`17,975`** | `32` |

### Domain Separation and `SFO^notperp_m` Wire Details
- Each XOF/hash call includes its ASCII domain tag (`"h"`, `"sk"`, `"noise"`, `"perm"`, `"key"`, `"rej"`) followed by a 1-byte parameter-set identifier (`0x01`, `0x03`, `0x05`).
- `ek = seed_ek (32 B) || s (ceil(n/8) B)`.
- `dk = seed_dk (32 B) || sk_rej (32 B) || ek`.
- `ct = u (ceil(n/8) B) || v (n_code/8 B) || salt (16 B)`.
- `pi = UnbiasedFisherYates(SHAKE256("perm" || param_id || u || salt || ek))` binds `u`, `salt`, and `ek` to eliminate multi-query `salt`-pinning reductions in ROM/QROM.
- `Decaps` always verifies the full serialized `(u', v') == (u, v)` (including canonical zero padding bits in `u[n_bytes - 1]`) in constant time and selects between `H("key" || ...)` and implicit rejection `J("rej" || sk_rej || u || v || salt)` without branching.

---

## 3. Constant-Time Engineering Summary

Every operation touching secret keys `(x, y)`, ephemeral noise `(r_1, r_2, e)`, or decrypted messages `m'` executes without secret-dependent branches or secret-dependent memory addresses:

1. **Polynomial Multiplication (`pihqc_gf2x_mul`)**: Constant-time recursive Karatsuba multiplication over `F_2[X]` followed by branchless reduction mod `(X^n - 1)`. Automatically uses hardware ARM64 `PMULL` (`vmull_p64`) or x86_64 `PCLMULQDQ` when enabled, or a branchless 64-bit portable C11 `clmul64` fallback (`-DPIHQC_FORCE_PORTABLE_GF2X`). Both backends are verified bit-for-bit identical.
2. **Secret Fixed-Weight Sampling (`pihqc_sample_fixed_weight_ct`)**: Sendrier's constant-time backward Fisher-Yates de-duplication with 64-bit multiply-high indexing (`< 2^-47` per-coordinate bias) followed by constant-time full-scan bit-vector scatter.
3. **Concatenated Decoder (`code_rm_rs.c`)**:
   - `GF(256)` multiplication and Fermat inversion `a^254` use zero secret-indexed lookup tables.
   - `RM(1,7)^5` uses bitwise constant-time encoding, 7-stage branchless FWHT, and branchless `ct_gt_u32` ML argmax.
   - `RS[n_1, k_rs]` uses constant-time Berlekamp-Massey (fixed-shift `B <- z * B` every iteration), Chien search, and Forney evaluation.
4. **Public Coordinate Permutation (`pihqc_sample_perm_unbiased`, `pihqc_apply_perm_trunc`)**: `pi` is derived strictly from public `(u, salt, ek)` via exact Lemire 32-bit rejection-sampled partial Fisher-Yates (**exact 0.0 TV bias**, rejection rate `< 0.0023%`, zero secret leakage). Bit gather indexes only public `perm[k]` and extracts/packs bits branchlessly.
5. **Ciphertext Comparison and Implicit Rejection**: `ct_memeq` + `ct_select_bytes`, reusing public `pi` during re-encryption so `Decaps` never branches on `u' == u`.
6. **Memory Hygiene, Stack Safety, and CSPRNG**: Never uses `rand()`. Uses `arc4random_buf` (macOS/BSD) or `/dev/urandom` (Linux) for live randomness, deterministic SHAKE256 DRBG for reproducible KATs, heap-allocated single-block scratch workspaces (`calloc`, checked for `NULL`, wiped via compiler-elision-proof `pihqc_secure_zero()` and freed on every exit path) keeping every `libpihqc.a` function stack frame strictly `<= 4 KiB` (`-Wframe-larger-than=4096 -Werror`) and verified live on a 128 KiB `pthread` stack (musl thread limit).

---

## 4. Measured Benchmarks (Apple M5 Pro, Apple Clang 21.0.0, `-O3 -mcpu=native`)

### 4.1 Hardware ARM64 PMULL Constant-Time Karatsuba (Default Build)

| Parameter Set | `KeyGen` Median / Mean | `Encaps` Median / Mean | `Decaps` Median / Mean | `pi`-Gen Only Median / Mean |
| :--- | ---: | ---: | ---: | ---: |
| **`pi-HQC-128`** (200 iters) | **`68.0 us`** (`0.068 ms`) / `68.5 us` | **`241.0 us`** (`0.241 ms`) / `242.7 us` | **`346.0 us`** (`0.346 ms`) / `348.1 us` | `95.0 us` / `95.8 us` |
| **`pi-HQC-192`** (150 iters) | **`141.0 us`** (`0.141 ms`) / `141.9 us` | **`480.5 us`** (`0.480 ms`) / `481.5 us` | **`684.0 us`** (`0.684 ms`) / `685.6 us` | `170.0 us` / `170.8 us` |
| **`pi-HQC-256`** (100 iters) | **`270.0 us`** (`0.270 ms`) / `270.5 us` | **`841.0 us`** (`0.841 ms`) / `841.2 us` | **`1214.0 us`** (`1.214 ms`) / `1220.0 us` | `257.0 us` / `258.0 us` |

### 4.2 Pure Portable C11 Fallback (`-DPIHQC_FORCE_PORTABLE_GF2X`, Zero SIMD/Hardware Crypto)

| Parameter Set | `KeyGen` Median | `Encaps` Median | `Decaps` Median | `pi`-Gen Only Median |
| :--- | ---: | ---: | ---: | ---: |
| **`pi-HQC-128`** | `516.0 us` (`0.516 ms`) | `1137.0 us` (`1.137 ms`) | `1693.0 us` (`1.693 ms`) | `94.0 us` |
| **`pi-HQC-192`** | `1749.0 us` (`1.749 ms`) | `3700.5 us` (`3.700 ms`) | `5515.0 us` (`5.515 ms`) | `166.0 us` |
| **`pi-HQC-256`** | `3639.0 us` (`3.639 ms`) | `7579.0 us` (`7.579 ms`) | `11327.5 us` (`11.328 ms`) | `251.5 us` |

---

## 5. Live Adversarial Weak-Key Survival Proof (C Reference Transcript)

The exact two adversarial valid-weight keys that collapse raw cyclic NIST HQC-128 (`98.00%` DFR on contiguous-burst `x_i = y_i = i`; `15.50%` DFR on stride-128 `x_i = y_i = 128*i mod n`) were executed live through `pi-HQC-128`, `pi-HQC-192`, and `pi-HQC-256` for **1,000 trials each (6,000 adversarial KEM runs total)**:

```
[5/6] LIVE Weak-Key Survival Proof (1,000 trials per adversarial key, all 3 levels)...
  pi-HQC-128 | Contiguous-burst key (x_i = y_i = i)     | fail=0/1000 (100.00% survival) | avg_wt=6644.9 (max=7724 <= W_det=9112) | avg_RM_fail=0.0000 (max=0/28, delta=6)
  pi-HQC-128 | Stride-128 key (x_i = y_i = 128*i mod n) | fail=0/1000 (100.00% survival) | avg_wt=6640.7 (max=7536 <= W_det=9112) | avg_RM_fail=0.0000 (max=0/28, delta=6)
  pi-HQC-192 | Contiguous-burst key (x_i = y_i = i)     | fail=0/1000 (100.00% survival) | avg_wt=14873.6 (max=16968 <= W_det=20604) | avg_RM_fail=0.0000 (max=0/48, delta=12)
  pi-HQC-192 | Stride-128 key (x_i = y_i = 128*i mod n) | fail=0/1000 (100.00% survival) | avg_wt=14876.9 (max=16696 <= W_det=20604) | avg_RM_fail=0.0000 (max=0/48, delta=12)
  pi-HQC-256 | Contiguous-burst key (x_i = y_i = i)     | fail=0/1000 (100.00% survival) | avg_wt=25202.5 (max=28118 <= W_det=35112) | avg_RM_fail=0.0000 (max=0/70, delta=19)
  pi-HQC-256 | Stride-128 key (x_i = y_i = 128*i mod n) | fail=0/1000 (100.00% survival) | avg_wt=25198.7 (max=28296 <= W_det=35112) | avg_RM_fail=0.0000 (max=0/70, delta=19)
  [PASS] 6,000/6,000 adversarial weak-key trials survived (0 failures, 100.00%).
```

Across all 6,000 adversarial runs (292,000 `RM(1,7)^5` blocks), **zero** KEM failures and **zero** inner-block failures occurred (`max_RM_fail = 0`).

---

## 6. `pi-vault` Triple-Hybrid Quantum-Proof File Sealer CLI

`pi-vault` protects files simultaneously under **three independent cryptographic assumptions**:

1. **Classical Elliptic Curve**: `X25519` (RFC 7748, `32 B` pk / `32 B` ct)
2. **Post-Quantum Module-Lattice**: `ML-KEM-1024` (NIST FIPS 203, Level 5, `1,568 B` pk / `1,568 B` ct)
3. **Post-Quantum Code-Based**: `pi-HQC-256` (NIST Level 5, Lean-4-Certified Worst-Case Zero-Weak-Key DFR `< 2^-256.58`, `12,391 B` pk / `17,975 B` ct)

### Key & Container Sizes
- **Public key (`alice.pub`)**: `14,007 B` (`13,991 B` raw triple-hybrid public key = `13.99 KB` + `16 B` header)
- **Secret key (`alice.sec`)**: `17,271 B` (created atomically with mode `0600`)
- **Sealed container header**: `19,655 B` (`80 B` metadata + `32 B` X25519 ct + `1,568 B` ML-KEM-1024 ct + `17,975 B` `pi-HQC-256` ct)
- **KEM Combiner**: Domain-separated `SHA3-512` (`"pi-vault-v1|X25519+ML-KEM-1024+pi-HQC-256|AES-256-GCM" || ss_x25519 || ss_mlkem || ss_pihqc || ct_x25519 || ct_mlkem || ct_pihqc || pk_hash || file_salt`)
- **Streaming AEAD & Atomic I/O**: `AES-256-GCM` in `64 KiB` chunks; per-chunk 45-byte AAD binds `SHA3-256(header) || chunk_idx || final_flag || pt_len` to prevent header tampering, chunk reordering, truncation, and trailing-byte injection. Decryption streams into a unique sibling temporary file (`O_CREAT | O_EXCL | O_NOFOLLOW`, mode `0600`), calls `fsync` + `close`, and commits atomically only after `final_flag == 1` and exact EOF verification pass (leaving any pre-existing output file untouched on authentication failure). Key generation and outputs refuse symlinks (`O_NOFOLLOW`) and refuse accidental overwrites (`O_EXCL`) unless `-f` / `--force` is explicitly supplied.

### Usage

```bash
./pi-vault keygen  -o alice [-f|--force]
./pi-vault encrypt -r alice.pub -i secret.pdf -o secret.pdf.pivault [-f|--force]
./pi-vault inspect -i secret.pdf.pivault
./pi-vault decrypt -k alice.sec -i secret.pdf.pivault -o restored.pdf [-f|--force]
```

### Verified End-to-End Performance & Security Results (Apple M5 Pro)

- **10 MiB (10,485,760 B) binary file end-to-end wall-clock** (including process startup, all 3 KEMs, SHA3-512 combiner, 160 AES-256-GCM chunks, and disk I/O):
  - **Encrypt**: **`9.70 ms` (`1,030.6 MiB/s`)**
  - **Decrypt**: **`9.54 ms` (`1,048.7 MiB/s`)**
  - **SHA-256**: 100% bit-exact match across `0 B`, `1 B`, `65,536 B`, `65,537 B`, and `10,485,760 B` files.
- **Adversarial rejection suite (`8/8` passed, zero partial output left on disk)**: wrong secret key, 1-bit flip in `file_salt`, 1-bit flip in `X25519` ct, 1-bit flip in `ML-KEM-1024` ct, 1-bit flip in `pi-HQC-256` ct, 1-bit flip in encrypted payload body, truncated final chunk, and trailing unauthenticated byte.

---

## 7. Build and Verification Commands

```bash
make all            # Builds libpihqc.a, test_pihqc, and pi-vault (-Wall -Wextra -Werror -O3)
make test           # Runs full test_pihqc (KATs + 6,000 weak-key trials + benchmarks) and test_pivault.sh
make test-portable  # Verifies forced portable C11 GF2X fallback matches hardware PMULL KATs bit-for-bit
make test-asan      # Runs AddressSanitizer + UndefinedBehaviorSanitizer across both test_pihqc and pi-vault
```

All four verification targets (`make all`, `make test`, `make test-portable`, `make test-asan`) pass with zero warnings, zero errors, and zero sanitizer findings.
