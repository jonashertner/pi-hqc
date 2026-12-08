---
title: "pi-HQC: Unconditional Zero-Weak-Key Code-Based Key Encapsulation Mechanism and Triple-Hybrid Container Format"
abbrev: "pi-HQC KEM & Triple-Hybrid"
docname: draft-hertner-cfrg-pihqc-00
category: info
submissiontype: IRTF
ipr: trust200902
area: IRTF
workgroup: CFRG
date: 2026-12-08
author:
  - fullname: Jonas Hertner
    initials: J.
    surname: Hertner
    organization: Brave New Cryptography (brave.new)
    email: jonashertner@pm.me
    uri: https://brave.new
keyword:
  - post-quantum cryptography
  - KEM
  - HQC
  - pi-HQC
  - code-based cryptography
  - hybrid KEM
---

> **STATUS: DRAFT FOR REVIEW (Individual Internet-Draft Skeleton targeting IRTF CFRG / IETF LAMPS).**
> This document is a pre-submission draft prepared for community review and interoperability verification. It has not yet been submitted to the IETF Datatracker. All IPR associated with this specification is covered by an irrevocable royalty-free patent non-assertion pledge compatible with IETF BCP 79 / RFC 8179 (see `PATENTS.md`).

--- abstract

This document specifies **pi-HQC**, a family of post-quantum code-based Key Encapsulation Mechanisms (KEMs) (`pi-HQC-128`, `pi-HQC-192`, and `pi-HQC-256`) targeting NIST security categories 1, 3, and 5. Built directly atop the Hamming Quasi-Cyclic (HQC) framework selected by NIST (NIST IR 8545), pi-HQC masks ciphertext error vectors using a public, ciphertext-bound coordinate permutation derived via exact Lemire 32-bit rejection-sampled partial Fisher-Yates over `W_det`-sized primitive-root-2 prime rings with weight law `w_r = w, w_e = 2*w`. This design eliminates secret weak keys unconditionally, achieves machine-checked worst-case inner-block decryption failure (`>= delta + 1` of `n_1` `RM(1,7)^5` blocks failing ML decoding) strictly below `2^-129`, `2^-192`, and `2^-256` (exact rational bounds `< 2^-129.43`, `< 2^-192.75`, and `< 2^-256.58`) across all valid fixed keys under a uniform random permutation (`SHAKE256` ROM) in Lean 4.36.0, requires zero additional ciphertext bytes for the permutation, and preserves an exact zero-loss IND-CPA reduction to parity-constrained Quasi-Cyclic Syndrome Decoding (`2-QCSD-Parity` and `3-QCSD-Parity`). Outer Reed-Solomon decoding, C11/JS code correspondence, computational `2/3-QCSD-Parity` hardness, and compiled timing/side-channel behavior lie outside the Lean 4 proof.

This document also specifies the **Triple-Hybrid Composite KEM (`X25519-MLKEM1024-piHQC256`)** and the streaming authenticated **`.pivault`** file container format (`PIVAULT1`), pairing the new research construction `pi-HQC-256` with `X25519` and `NIST FIPS 203 ML-KEM-1024` in a defense-in-depth suite designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised.

--- middle

# 1. Introduction

Post-quantum cryptographic migration benefits substantially from cryptographic diversity across distinct mathematical hardness assumptions. While ML-KEM (NIST FIPS 203) provides highly compact module-lattice key encapsulation, code-based KEMs offer an independent fallback immune to algebraic lattice attacks.

Classic McEliece achieves exact zero DFR (`0`) but requires public keys between 261 KB and 1.36 MB. Standard HQC achieves compact keys (2.2 KB to 7.2 KB), but its raw cyclic ring formulation lacks an unconditional worst-case DFR proof and admits concrete valid-weight weak keys: for example, one deliberately structured adversarial contiguous-burst key triggers `392 / 400` (`98.00%`) decryption failures in NIST HQC-128 vs `0 / 400` on random keys. Although honest HQC `KeyGen` hits such structured keys with negligible probability, eliminating weak keys unconditionally removes weak-key proof gaps in IND-CCA reductions and defends against maliciously chosen keys.

`pi-HQC` bridges this gap by applying a deterministic, public, `u`-bound coordinate permutation `pi in S_n` to HQC's ciphertext masking over prime primitive-root-2 rings sized so that the deterministic worst-case error weight `W_det = 2*w*w_r + w_e` satisfies `W_det / n` in `[0.338, 0.356]`. Public keys span `3,401 B` to `12,391 B` (`70.7x` to `109.6x` smaller than Classic McEliece) with zero extra ciphertext bytes for `pi`.

## 1.1. Conventions and Terminology

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119, RFC 8174) when, and only when, they appear in all capitals.

All multi-byte integer encodings in this document are **little-endian** unless explicitly noted otherwise. Byte arrays are indexed starting at `0`. Bit `i` of a byte array `B` corresponds to `(B[i >> 3] >> (i & 7)) & 1`.

---

# 2. Cryptographic Primitives and Notation

`pi-HQC` relies exclusively on FIPS 202 Keccak primitives:

- `SHAKE256(M, L)`: Extendable-Output Function (FIPS 202) absorbing `M` and squeezing `L` bytes.
- `SHA3-256(M)`: 32-byte hash function (FIPS 202).
- `SHA3-512(M)`: 64-byte hash function (FIPS 202). Truncated outputs `SHA3-512(M)[0..31]` denote the first 32 bytes.

Polynomials in the quotient ring `R = F_2[X] / (X^n - 1)` are represented in canonical little-endian bit order inside `n_bytes = ceil(n / 8)` bytes, where bit `i` (`0 <= i < n`) is the coefficient of `X^i`. Unused high bits `n .. 8*n_bytes - 1` of the final byte `B[n_bytes - 1]` MUST be zeroed in canonical encodings (`last_byte_mask = (1 << (n & 7)) - 1`).

---

# 3. Canonical Parameter Sets

`pi-HQC` defines three canonical parameter sets, all sharing inner duplicated first-order Reed-Muller code `RM(1, 7)^5` (`m = 5`, `n_2 = 640` bits per symbol) and weight law `w_r = w, w_e = 2*w`:

| Parameter | `pi-HQC-128` | `pi-HQC-192` | `pi-HQC-256` |
| :--- | ---: | ---: | ---: |
| NIST Security Category | 1 | 3 | 5 |
| Domain Parameter ID (`param_id`) | `0x01` | `0x03` | `0x05` |
| Ring Degree `n` (Prime, `ord_n(2) = n - 1`) | `26947` | `59083` | `98869` |
| `n_bytes = ceil(n / 8)` | `3369` | `7386` | `12359` |
| `last_byte_mask` | `0x07` | `0x07` | `0x1F` |
| Outer RS Length `n_1` (bytes) | `28` | `48` | `70` |
| Message Dimension `k_rs` (bytes) | `16` | `24` | `32` |
| RS Error-Correction Radius `delta` | `6` | `12` | `19` |
| Inner RM Duplication `m` | `5` | `5` | `5` |
| Concatenated Code Length `n_code = 640 * n_1` (bits) | `17920` | `30720` | `44800` |
| `n_code_bytes = n_code / 8` | `2240` | `3840` | `5600` |
| Secret Key Weight `w` | `67` | `101` | `132` |
| Ephemeral Weight `w_r` | `67` | `101` | `132` |
| Error Weight `w_e` | `134` | `202` | `264` |
| Worst-Case Weight Ceiling `W_det = 2*w*w_r + w_e` | `9112` | `20604` | `35112` |
| Encapsulation Key Size `\|ek\|` (bytes) | `3401` | `7418` | `12391` |
| Decapsulation Key Size `\|dk\|` (bytes) | `3465` | `7482` | `12455` |
| Ciphertext Size `\|ct\|` (bytes) | `5625` | `11242` | `17975` |
| Shared Secret Size `\|ss\|` (bytes) | `32` | `32` | `32` |
| Salt Size `\|salt\|` (bytes) | `16` | `16` | `16` |
| Certified Worst-Case DFR Upper Bound | `< 2^-129` | `< 2^-192` | `< 2^-256` |

All three ring degrees satisfy `Nat.Prime n`, `ord_n(2) = n - 1`, and irreducibility of `Phi_n(X) = 1 + X + ... + X^{n-1}` over `F_2`.

---

# 4. Domain Separation and Sub-Algorithms

## 4.1. Domain Separation Table

Every SHAKE256 and SHA3-512 call MUST absorb an explicit ASCII domain tag followed immediately by the 1-byte `param_id` (`0x01`, `0x03`, or `0x05`):

| Operation | Primitive | Input Transcript | Output |
| :--- | :--- | :--- | :--- |
| Public polynomial `h` | `SHAKE256` | `"h" \|\| param_id \|\| seed_ek` | `n_bytes` (high padding bits masked to 0) |
| Secret key `(x, y)` | `SHAKE256` | `"sk" \|\| param_id \|\| seed_dk` | Sequential `SampleFixedWeight(w)` twice |
| Noise `(r_1, r_2, e)` | `SHAKE256` | `"noise" \|\| param_id \|\| m \|\| ek \|\| salt` | Sequential `SampleFixedWeight(w_r, w_r, w_e)` |
| Public permutation `pi` | `SHAKE256` | `"perm" \|\| param_id \|\| u_bytes \|\| salt \|\| ek` | Unbiased partial Fisher-Yates (`n_code` indices) |
| Valid shared secret `K` | `SHA3-512` | `"key" \|\| param_id \|\| m \|\| u \|\| v \|\| salt` | First 32 bytes |
| Rejection secret `K_rej` | `SHA3-512` | `"rej" \|\| param_id \|\| sk_rej \|\| u \|\| v \|\| salt` | First 32 bytes |

## 4.2. Constant-Time Secret Fixed-Weight Sampler (`SampleFixedWeight`)

To sample a secret polynomial of exact Hamming weight `t` in `{0, ..., n - 1}` from an active `SHAKE256` stream `XOF`:

1. Squeeze `8 * t` bytes from `XOF`, interpreted as `t` little-endian `uint64` values `r_0, ..., r_{t-1}`.
2. For `i = 0 .. t - 1`, compute:
   `support[i] = i + floor((r_i * (n - i)) / 2^64)`
   using exact 64x32-to-96-bit unsigned multiplication (high 32 bits of the 96-bit product).
3. Perform Sendrier's constant-time backward de-duplication:
   For `i = t - 1` down to `0`:
   if there exists `j` with `i < j < t` such that `support[j] == support[i]`, set `support[i] = i` (using constant-time bitmasks).
4. Scatter `support[0 .. t - 1]` into an `n`-bit polynomial using constant-time word scans (no secret-indexed memory stores).

## 4.3. Exact Lemire 32-Bit Rejection-Sampled Partial Fisher-Yates (`UnbiasedFisherYates`)

Because `(u_bytes, salt, ek)` are strictly public inputs in both `Encaps` and `Decaps` (where `u_bytes` is the canonical `n_bytes` little-endian encoding of `u` with unused high bits masked to `0`), `pi` MUST be sampled with **exact zero statistical bias** using Lemire's 32-bit rejection method (matching `c/src/gf2x.c` bit-for-bit):

1. Initialize an array `pool[0 .. n - 1]` with `pool[i] = i`.
2. Initialize a byte-buffered little-endian `uint32` stream reading sequentially from `XOF("perm" || param_id || u_bytes || salt || ek)`. (Buffering `544`-byte = `4 * 136`-byte = `136` `uint32` blocks, as in `c/src/gf2x.c`, is bit-for-bit identical to squeezing 4 bytes per draw because `SHAKE256` is a sequential byte stream.)
3. For `i = 0` to `n_code - 1`:
   - Let `range = n - i` (`1 <= range < 2^32`).
   - Execute `LemireU32(stream, range)`:
     ```
     x = NextLittleEndianU32(stream)
     m = uint64(x) * uint64(range)
     l = uint32(m)                     // low 32 bits: (x * range) mod 2^32
     if l < range:                     // fast-path guard (always holds when l < t since t < range)
         t = uint32(0 - range) % range // unsigned 32-bit ((2^32 - range) mod range) = 2^32 mod range
         while l < t:
             x = NextLittleEndianU32(stream)
             m = uint64(x) * uint64(range)
             l = uint32(m)
     offset = uint32(m >> 32)          // high 32 bits: floor((x * range) / 2^32) in [0, range - 1]
     ```
   - Set `j = i + offset` and swap `pool[i]` with `pool[j]`.
4. Output `perm[0 .. n_code - 1] = pool[0 .. n_code - 1]`.

**Exact Rejection Threshold and Unbiasedness Proof:** In unsigned 32-bit arithmetic, `uint32(0 - range)` equals `2^32 - range`, so the final modular reduction `% range` sets `t = ((2^32 - range) mod range) = 2^32 mod range` with `0 <= t < range`. Writing `2^32 = q * range + t` where `q = floor(2^32 / range)`, for every bucket `k in {0, ..., range - 1}` the acceptance condition `floor(x * range / 2^32) = k` and `(x * range) mod 2^32 >= t` is equivalent to `x * range in [k * 2^32 + t, (k + 1) * 2^32)`. Because this interval has exact length `2^32 - t = q * range`, it contains exactly `q` multiples of `range` for every `k`, making `offset` mathematically uniform on `{0, ..., range - 1}` (exact 0.0 TV bias in the ROM), with per-step rejection probability `t / 2^32 < range / 2^32 <= n / 2^32 < 0.00231%`. Because `t < range`, the `if l < range` check skips the modulo division whenever `l >= range` with zero change to the acceptance region `l >= t`.

Applying `Trunc_{n_code}(pi(z))` to an `n`-bit vector `z` sets output bit `k` (`0 <= k < n_code`) to bit `perm[k]` of `z`. Implementations MUST extract and insert bits using branchless bitwise operations (public index `perm[k]`, zero secret-dependent branches).

## 4.4. Concatenated Error-Correcting Code (`RS[n_1, k_rs] o RM(1, 7)^5`)

- **Outer Code `RS[n_1, k_rs]` over `GF(256)`:**
  - Defining field polynomial: `p(x) = x^8 + x^4 + x^3 + x^2 + 1` (`0x11D`), primitive element `alpha = 2`.
  - Narrow-sense generator polynomial: `g(X) = prod_{i=1}^{2*delta} (X - alpha^i)`.
  - Systematic encoding places parity symbols in positions `0 .. 2*delta - 1` and message bytes `m[0 .. k_rs - 1]` in positions `2*delta .. n_1 - 1`.
  - Exact generator polynomial coefficients (low degree `X^0` to high degree `X^{2*delta}`):
    - `pi-HQC-128` (`deg 12`): `[120, 252, 175, 132, 170, 167, 147, 130, 51, 34, 193, 136, 1]`
    - `pi-HQC-192` (`deg 24`): `[193, 108, 199, 208, 173, 79, 45, 133, 251, 125, 44, 167, 198, 150, 174, 252, 218, 8, 197, 195, 20, 33, 197, 244, 1]`
    - `pi-HQC-256` (`deg 38`): `[245, 175, 87, 114, 20, 76, 222, 81, 234, 25, 47, 250, 50, 205, 90, 195, 250, 218, 33, 153, 134, 93, 204, 185, 240, 39, 227, 220, 61, 105, 136, 108, 190, 235, 247, 212, 37, 230, 1]`
- **Inner Code `RM(1, 7)^5` (length 640 bits per byte):**
  - Each RS byte `b = sum_{r=0}^7 b_r * 2^r` is encoded into a 128-bit first-order Reed-Muller codeword whose `j`-th bit (`0 <= j < 128`) is `b_7 XOR (popcount(j & (b & 0x7F)) & 1)`, duplicated 5 times consecutively (`640` bits = `10` little-endian `uint64` words).
  - Decoding MUST perform exact maximum-likelihood decoding via 128-point Fast Walsh-Hadamard Transform over the majority correlation vector `a[j] = 5 - 2 * sum_{r=0}^4 bit_{r,j}` using strictly branchless constant-time argmax.

---

# 5. Wire Formats and KEM Algorithms (`SFO^notperp_m`)

## 5.1. Serialization Wire Formats

- **Encapsulation Key `ek`** (`32 + n_bytes` bytes):
  `ek = seed_ek (32 B) || s (n_bytes B)`
- **Decapsulation Key `dk`** (`64 + |ek|` bytes):
  `dk = seed_dk (32 B) || sk_rej (32 B) || ek (|ek| B)`
- **Ciphertext `ct`** (`n_bytes + n_code_bytes + 16` bytes):
  `ct = u (n_bytes B) || v (n_code_bytes B) || salt (16 B)`
- **Shared Secret `ss`**: `32` bytes.

## 5.2. `KeyGen()`, `Encaps(ek)`, and `Decaps(dk, ct)`

1. **`KeyGen()`:**
   - Sample `seed_ek, seed_dk, sk_rej <-$ {0,1}^{256}`.
   - Expand `h` from `("h", param_id, seed_ek)` and `(x, y)` from `("sk", param_id, seed_dk)`.
   - Compute `s = x + h * y mod (X^n - 1)` and serialize `ek = seed_ek || s`, `dk = seed_dk || sk_rej || ek`.
2. **`Encaps(ek)`:**
   - Sample `m <-$ {0,1}^{8 * k_rs}` and `salt <-$ {0,1}^{128}`.
   - Expand `(r_1, r_2, e)` from `("noise", param_id, m, ek, salt)`.
   - Compute `u = r_1 + h * r_2 mod (X^n - 1)` and serialize `u_bytes` (with high padding bits zeroed).
   - Derive `pi = UnbiasedFisherYates(XOF("perm" || param_id || u_bytes || salt || ek))`.
   - Compute `v = Encode(m) XOR Trunc_{n_code}(pi(s * r_2 + e))` and serialize `v_bytes`.
   - Compute `K = SHA3-512("key" || param_id || m || u_bytes || v_bytes || salt)[0..31]`.
   - Output `ct = u_bytes || v_bytes || salt` and `K`.
3. **`Decaps(dk, ct)`:**
   - Parse `dk = (seed_dk, sk_rej, ek)` and `ct = (u_bytes, v_bytes, salt)`.
   - Expand `h` from `seed_ek` and `(x, y)` from `seed_dk`.
   - Derive public `pi = UnbiasedFisherYates(XOF("perm" || param_id || u_bytes || salt || ek))`.
   - Compute `y_dec = v XOR Trunc_{n_code}(pi(u * y))` and decode `m' = Decode(y_dec)` in constant time.
   - Re-encrypt `m'` under `(ek, salt)` reusing `pi` (without branching on `u' == u`) to obtain serialized `(u'_bytes, v'_bytes)`.
   - Perform constant-time bytewise comparison `ok = ct_memeq(u'_bytes, u_bytes, n_bytes) & ct_memeq(v'_bytes, v_bytes, n_code_bytes)` (verifying canonical zero padding bits in `u_bytes[n_bytes - 1]` automatically).
   - Compute BOTH `K_ok = SHA3-512("key" || param_id || m' || u_bytes || v_bytes || salt)[0..31]` and `K_rej = SHA3-512("rej" || param_id || sk_rej || u_bytes || v_bytes || salt)[0..31]`.
   - Return `ct_select(K_ok, K_rej, ok)` in constant time.

---

# 6. Known-Answer Test (KAT) Vectors

Deterministic KATs are generated by initializing a `SHAKE256` DRBG with the exact ASCII parameter-set name (`"pi-HQC-128"`, `"pi-HQC-192"`, or `"pi-HQC-256"`), squeezing `96` bytes for `coins_kg = seed_ek (32) || seed_dk (32) || sk_rej (32)`, and immediately squeezing `k_rs + 16` bytes for `coins_enc = m (k_rs) || salt (16)` (matching `c/tests/test_pihqc.c`):

### `pi-HQC-128` (DRBG seed = `"pi-HQC-128"`)
- `SHA3-256(ek)` = `7fbb9dd938fc6152dcb32891d8583dff81987f15f3c66a8dcad9b2be405e3fc9` (prefix `7fbb9dd938fc6152`)
- `SHA3-256(dk)` = `0b7919d677ce5c54fcc215211d343249633f2c51eb64437c7bdb95948538af58`
- `SHA3-256(ct)` = `1856c4c1e332cef749f7bdd430a71216c2338a00f8eb975ce153d35ab7db6f8c` (prefix `1856c4c1e332cef7`)
- `ss`           = `8b748addde6a07800cfb26c81827e2b3938a2e9f1083248db4020b32244467a2` (prefix `8b748addde6a0780`)

### `pi-HQC-192` (DRBG seed = `"pi-HQC-192"`)
- `SHA3-256(ek)` = `4cbcd4e91b4298596921f066d365e44a070d7a95e4fcff21be37e53966805cee` (prefix `4cbcd4e91b429859`)
- `SHA3-256(dk)` = `a46d0185d2dd646def98e9b8de8dfb3e5e609e614646f58166b07c5a8ac45b7c`
- `SHA3-256(ct)` = `44a247b4037d3c47f156f51ecd7a0a041fa6ddf881cab183d3ffafd329dc33ee` (prefix `44a247b4037d3c47`)
- `ss`           = `e1990eddf9098e732ea47bcc05bf5d115b16dc3a05a38eb5389ce1e8657e9034` (prefix `e1990eddf9098e73`)

### `pi-HQC-256` (DRBG seed = `"pi-HQC-256"`)
- `SHA3-256(ek)` = `70d268b159976b67939d764db6dc7fabaf975c835e0622d8c200e0b7160429a5` (prefix `70d268b159976b67`)
- `SHA3-256(dk)` = `5fab5deca67527495ec610a1038dee0d6028f9b375737d1c256bac8067af0005`
- `SHA3-256(ct)` = `04514b822a173e30456b90c45be4ed7557cb7ce3ded3e347935ae9087e4daffb` (prefix `04514b822a173e30`)
- `ss`           = `2474f34c1506b40b7466f2c25de4089eee4997f3221eeb66559029086c84927a` (prefix `2474f34c1506b40b`)

---

# 7. Triple-Hybrid Composite KEM (`X25519-MLKEM1024-piHQC256`) and `.pivault` Format

For defense-in-depth deployment across three independent hardness assumptions (classical Curve25519 ECDLP, NIST FIPS 203 Module-LWE, and code-based QCSD), this document defines the composite suite **`X25519-MLKEM1024-piHQC256`** (`suite_id = 0x0105`), pairing the new research construction `pi-HQC-256` with `X25519` and `FIPS 203 ML-KEM-1024`. The composite suite is designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised.

## 7.1. Composite Key and Ciphertext Wire Layout

- **Raw Composite Public Key** (`13,991` bytes):
  `pk_x25519 (32 B) || pk_mlkem1024 (1,568 B) || ek_pihqc256 (12,391 B)`
- **Recipient Fingerprint:**
  `pk_hash = SHA3-256(pk_x25519 || pk_mlkem1024 || ek_pihqc256)` (`32` bytes).
- **Composite Ciphertext** (`19,575` bytes):
  `ct_x25519 (32 B) || ct_mlkem1024 (1,568 B) || ct_pihqc256 (17,975 B)`
- **IND-CCA2-Preserving Combiner (64-byte master secret):**
  ```
  master64 = SHA3-512(
      "pi-vault-v1|X25519+ML-KEM-1024+pi-HQC-256|AES-256-GCM"
      || ss_x25519 (32 B)
      || ss_mlkem1024 (32 B)
      || ss_pihqc256 (32 B)
      || ct_x25519 (32 B)
      || ct_mlkem1024 (1,568 B)
      || ct_pihqc256 (17,975 B)
      || pk_hash (32 B)
      || file_salt (16 B)
  )
  ```
  Low-order X25519 shared secrets (all-zero `ss_x25519`) MUST be rejected in constant time. `aead_key = master64[0..31]` (32 bytes) and `nonce_prefix = master64[32..35]` (4 bytes).

## 7.2. `.pivault` File Container Format (`PIVAULT1`)

### Key Files
- **Public key file (`*.pub`, `14,007` bytes):**
  `magic ("PIVPUB01", 8 B) || version (uint16 LE = 1) || suite_id (uint16 LE = 0x0105) || raw_pk_len (uint32 LE = 13991) || raw_pk (13991 B)`
- **Secret key file (`*.sec`, `17,271` bytes, POSIX mode `0600`):**
  `magic ("PIVSEC01", 8 B) || version (1) || suite_id (0x0105) || body_len (17255) || sk_x25519 (32) || pk_x25519 (32) || sk_mlkem1024 (3168) || pk_mlkem1024 (1568) || dk_pihqc256 (12455)`

### Container Header (`19,655` bytes)
| Offset | Length (B) | Field | Value / Description |
| ---: | ---: | :--- | :--- |
| `0` | `8` | `magic` | ASCII `"PIVAULT1"` |
| `8` | `2` | `version` | `0x0001` (uint16 LE) |
| `10` | `2` | `suite_id` | `0x0105` (`X25519-MLKEM1024-piHQC256`) |
| `12` | `4` | `chunk_size` | Default `65536` (`64 KiB`, max `16 MiB`) |
| `16` | `32` | `pk_hash` | `SHA3-256` of raw recipient composite public key |
| `48` | `16` | `file_salt` | Fresh 128-bit CSPRNG salt |
| `64` | `4` | `ct_x25519_len` | `32` |
| `68` | `4` | `ct_mlkem_len` | `1568` |
| `72` | `4` | `ct_pihqc_len` | `17975` |
| `76` | `4` | `reserved` | `0` |
| `80` | `19575` | `composite_ct` | `ct_x25519 \|\| ct_mlkem1024 \|\| ct_pihqc256` |

### Streaming Authenticated Payload (`AES-256-GCM`)
Let `header_hash = SHA3-256(hdr[0..19654])`. The payload consists of one or more sequential chunks (`chunk_idx = 0, 1, ...`, always at least 1 chunk including for 0-byte plaintexts):
- **Chunk Wire Framing:** `pt_len (uint32 LE) || final_flag (1 B, 0 or 1) || ciphertext (pt_len B) || gcm_tag (16 B)`
- **Per-Chunk 12-Byte Nonce:** `nonce_prefix (4 B) || uint64_le(chunk_idx)`
- **Per-Chunk 45-Byte AAD:** `header_hash (32 B) || uint64_le(chunk_idx) || final_flag (1 B) || uint32_le(pt_len)`
- Decryption MUST verify `final_flag == 1` on the last chunk, reject any trailing bytes after the final chunk, and unlink any partial output file on any authentication failure.

---

# 8. Security Considerations

1. **Hybrid-First Deployment:** `pi-HQC-256` is a new research construction. Implementers SHOULD deploy `pi-HQC` in hybrid combination with `X25519` and `FIPS 203 ML-KEM` (such as `X25519-MLKEM1024-piHQC256`, designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised) until the `w_r = w, w_e = 2*w` regime and `u`-bound permutation construction have undergone multi-year public cryptanalysis.
2. **Exact Lean 4 Proof Scope:** The companion Lean 4.36.0 formalization proves ring primality, `ord_n(2) = n - 1`, `GF(2)` cyclotomic irreducibility, and worst-case inner-block decryption failure (`>= delta + 1` of `n_1` `RM(1,7)^5` blocks failing ML decoding `< 2^-129 / 2^-192 / 2^-256`) across all valid fixed keys under an exact uniform random permutation (`SHAKE256` ROM). Outer Reed-Solomon decoding, C11/JS code correspondence, computational hardness (`2/3-QCSD-Parity`), FO/QROM reductions, and compiled timing/side-channel behavior lie outside the Lean 4 proof.
3. **Mandatory `u`-Binding:** Omitting `u_bytes` from the seed of `pi` invalidates the multi-query `SFO^notperp_m` reduction by enabling `salt`-pinning attacks. Implementations MUST bind `u_bytes`, `salt`, and `ek` exactly as specified in Section 4.1.
4. **Mandatory Zero-Bias Sampling of `pi`:** Naive modulo reduction without Lemire rejection (or omitting the final `% range` in `t = uint32(0 - range) % range`) breaks bit-exact interoperability or introduces statistical bias exceeding `2^-128`, invalidating the worst-case DFR proof.
5. **Constant-Time Execution:** All operations on `(x, y)`, `(r_1, r_2, e)`, `m'`, and ciphertext comparison MUST execute without secret-dependent branches or secret-dependent memory lookups. In the reference library `libpihqc.a`, constant-time execution is a C11 source-level design property not yet backed by automated `dudect` or `ctgrind` CI checks; compiled binaries SHOULD be audited against compiler-reintroduced branches (cf. ePrint 2026/693).
6. **`.pivault` Metadata and Authentication Boundaries:** The `.pivault` container header includes a **stable recipient fingerprint (`pk_hash`, offset 16, 32 bytes) in the clear**, enabling observers to correlate containers encrypted to the same recipient public key (no recipient anonymity). Moreover, `.pivault` provides authenticated confidentiality under the ephemeral shared secret and includes **no sender signature**; anyone possessing a recipient's public key can seal a valid `.pivault` container addressed to that recipient. Applications requiring sender authentication or non-repudiation MUST apply a separate digital signature.

---

# 9. IANA Considerations

This draft requests no immediate IANA allocations. Upon adoption by CFRG, LAMPS, TLS, or IPSECME, code points may be requested in the HPKE KEM Identifiers, TLS NamedGroup, X.509 AlgorithmIdentifier, and IKEv2 Key Exchange Method registries for `pi-HQC-128`, `pi-HQC-192`, `pi-HQC-256`, and `X25519-MLKEM1024-piHQC256`.

---

# 10. Informative References

- **[FIPS202]** NIST, "SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions", FIPS PUB 202, August 2015.
- **[FIPS203]** NIST, "Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM)", FIPS PUB 203, August 2024.
- **[NISTIR8545]** G. Alagic et al., "Status Report on the Fourth Round of the NIST Post-Quantum Cryptography Standardization Process", NIST IR 8545, March 2025.
- **[RFC7748]** A. Langley, M. Hamburg, and S. Turner, "Elliptic Curves for Security", RFC 7748, January 2016.
- **[RFC8179]** S. Bradner and J. Contreras, "Intellectual Property Rights in IETF Technology", BCP 79, RFC 8179, May 2017.
- **[LEMIRE2019]** D. Lemire, "Fast Random Integer Generation in an Interval", ACM TOMACS 29(1), 2019.
- **[PAPER-G]** J. Hertner, "pi-HQC: Unconditional Worst-Case Zero-Weak-Key Code-Based Key Encapsulation with Machine-Checked Lean 4 Proofs and Triple-Hybrid Deployment", December 2026 (`paper/pi_hqc_paper.pdf`).
