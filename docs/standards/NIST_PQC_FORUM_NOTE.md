> **STATUS: DRAFT FOR REVIEW BEFORE SENDING**
> **Target Mailing List:** NIST PQC Forum (`pqc-forum@list.nist.gov`)
> **Proposed Subject:** `[pi-HQC] Concrete weak-key collapse in raw cyclic HQC-128, a zero-bandwidth-overhead u-bound permutation profile, Lean 4.36.0 pure-kernel DFR proof, and constant-time C11 benchmarks`
> **Author:** Jonas Hertner (`jonashertner@pm.me`, ORCID `0009-0009-4575-8521`)
> **Date:** December 8, 2026

---

Dear NIST PQC team and community members,

We are sharing a self-contained technical package (**pi-HQC**, Paper G) together with a complete pure-kernel Lean 4.36.0 formalization, a zero-dependency constant-time C11 reference implementation, and reproducible Python verification scripts, and we warmly invite community cryptanalysis and review as HQC advances toward FIPS 207 standardization.

### 1. Concrete Weak-Key Collapse and Structural Barriers in Raw Cyclic HQC-128

While recent 2025/2026 refinements (Bitzer et al., ePrint 2025/2259 / EUROCRYPT 2026; Annechini, Barenghi, and Pelosi, ePrint 2026/795 / ISIT 2026; and our companion Lean 4 formalization Paper F, `hqc-dfr-lean`, Zenodo DOI `10.5281/zenodo.24956847`) substantially improved average-case HQC DFR modeling beyond i.i.d. BSC assumptions, unmodified raw cyclic HQC over `R = F_2[X]/(X^n - 1)` still exhibits two foundational gaps:

1. **Concrete valid-weight weak keys in official NIST HQC-128 (`n = 17669, w = 66, w_r = w_e = 75, n_1 = 46, delta = 15, m = 3`):**
   Using exact Fast Walsh-Hadamard Transform (FWHT) ML decoding of `RM(1, 7)^3` over 400 honest uniform random `(r_1, r_2, e)` trials per key (`scripts/raw_hqc_weak_key_demo.py`):
   - **One deliberately structured adversarial contiguous-burst key** (`x = y = {0, 1, ..., 65}`): average `wt(e') = 6008.6` (`0.3401 n`), average `21.558 / 46` failed `RM(1,7)^3` blocks (max `31`), yielding **`392 / 400` (`98.00%`) failures**.
   - **Stride-128 adversarial key** (`x = y = {128*i : 0 <= i < 66}`): average `wt(e') = 5990.2` (`0.3390 n`), average `7.973 / 46` failed blocks (max `28`), yielding **`62 / 400` (`15.50%`) failures**.
   - **Typical random key control**: average `wt(e') = 6007.0` (`0.3400 n`), average `0.018 / 46` failed blocks (max `1`), **`0 / 400` failures**.
   - **Sharpness of `W_det`:** Explicit valid-weight polynomials attain `wt(x*r_2 + y*r_1 + e) = 9,975 = W_det = 0.5645 n > n/2` with zero mod-2 cancellations, causing 26 / 46 block failures (`100%` failure).
2. **Obstructions to unconditional raw-cyclic proofs:** In Paper G (Section 2.2), we also document nine concrete structural barriers (`C1` to `C9`) obstructing unconditional raw-cyclic Cyclic-to-Symmetric Replacement (`CSR`) across good-key, single-sum, Walsh-Hadamard (exact `>= 2^{+171.36}` Jensen blowup at an official `RM(1,7)^5` codeword on HQC-192), exact `2^13` FWHT refutation of universal `C_CSR <= 1`, and typical-key cosine-wave cyclic Hoeffding-Ehrenfest supermartingale blowup (`+150.5` to `+366.2` bits).

To be completely clear: comparing **`392 / 400` failures on one deliberately structured adversarial key vs `0 / 400` on random keys**, honest uniform HQC `KeyGen` hits such structured keys with negligible probability. The true cryptographic gain of `pi-HQC` is **eliminating weak-key proof gaps in IND-CCA reductions** (without weak-key filtering or unproved raw-cyclic independence hypotheses) and **defending unconditionally against maliciously chosen keys**.

### 2. The `pi-HQC` Profile: Zero Extra Ciphertext Bytes, `w_r = w, w_e = 2w`, and Zero Weak Keys

`pi-HQC` makes two minimal protocol adjustments while preserving HQC's ring arithmetic, `RM(1,7)^5` inner code, shortened `RS[n_1, k_rs]` outer code, and `SFO^notperp_m` ciphertext framing:

1. **Public, `u`-Bound Coordinate Permutation (`0` extra ciphertext bytes):**
   In `Encaps` and `Decaps`, after `u = r_1 + h * r_2` is formed (and before `v` is masked/unmasked), both parties derive an exact unbiased partial permutation `pi = UnbiasedFisherYates(SHAKE256("perm" || param_id || u_bytes || salt || ek))` over `{0, ..., n - 1}` using Lemire's 32-bit rejection-sampled partial Fisher-Yates algorithm (for `i = 0 .. n_code - 1`, `range = n - i`, rejection threshold `t = ((2^32 - range) mod range) = 2^32 mod range`, implemented as `(uint32_t)(0U - range) % range`), and compute `v = m * G + Trunc_{n_code}(pi(s * r_2 + e))`.
   - Binding `u_bytes` inside the seed of `pi` closes multi-query `salt`-pinning in the `SFO^notperp_m` ROM/QROM reduction (`log2 C(n, w_r) >= 671.85` bits of worst-case `u` entropy even for `h = 0`).
   - Because `(u_bytes, salt, ek)` is 100% public, Lemire rejection sampling produces mathematically exact `Unif(S_n)` (0.0 TV bias in the ROM) with zero secret-dependent branching and requires no Benes network.
   - Standard game hopping preserves an exact 0-bit-loss IND-CPA reduction to parity-constrained `2-QCSD-Parity` and `3-QCSD-Parity` (with exact truncated parity fiber size `2^{n - n_code - 1}` preserving `Adv_{Game 2} = 0`).
2. **Principled `w_r = w, w_e = 2w` Weight Law and `W_det`-Sized Primitive-Root-2 Prime Rings:**
   In `W_det = 2 * w * w_r + w_e`, each unit of `w_r` costs `2w` while each unit of `w_e` costs `1`. Simultaneously, setting `w_r = w, w_e = 2w` drives the non-uniform 3-block ISD optimum `x^* = (2 w_r - w_e)/(2 w_r + w_e)` to `0`, collapsing 3-block ISD to at least 2-block ISD even on hypothetical untruncated length-`n` ciphertexts while cutting `W_det` by `11.2%`.

Canonical parameter sets (all using `m = 5`, `n_2 = 640`, `ord_n(2) = n - 1`):

| Parameter Set | `n` (Prime) | `n_1, k_rs, delta` | `w, w_r, w_e` | `W_det` | `\|ek\|` (B) | `\|ct\|` (B) | Exact WC DFR | BJMM-d3-DOOM (bit-ops) |
| :--- | ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| **`pi-HQC-128`** | `26947` | `28, 16, 6` | `67, 67, 134` | `9112` | `3,401` | `5,625` | `< 2^-129.43` | `143.38` (`+3.26` vs HQC-128) |
| **`pi-HQC-192`** | `59083` | `48, 24, 12` | `101, 101, 202` | `20604` | `7,418` | `11,242` | `< 2^-192.75` | `211.85` (`+3.82` vs HQC-192) |
| **`pi-HQC-256`** | `98869` | `70, 32, 19` | `132, 132, 264` | `35112` | `12,391` | `17,975` | `< 2^-256.58` | `273.94` (`+4.22` vs HQC-256) |

Canonical `pi-HQC` public keys are `70.7x` to `109.6x` smaller than Classic McEliece (`3.32 KiB` to `12.10 KiB`, i.e., `3.40 KB` to `12.39 KB`), total handshake bandwidth `|ek| + |ct|` is `1.35x` to `1.40x` official NIST HQC, and all three sets pass all 16 classical and quantum ISD audit checks in `scripts/optimize_pihqc_params.py`, strictly beating NIST IR 8545 HQC on every key-recovery (`+3.26` to `+4.22` bits on BJMM-d3-DOOM) and 3-block ciphertext-recovery metric while the 2-block `u`-only bound (`w_r = w`) matches `pi-HQC`'s own key-recovery bound and strictly exceeds NIST HQC's key-recovery security.

### 3. Pure-Kernel Lean 4.36.0 Verification (`4,071` LOC, Standard Axioms Only)

The unconditional worst-case inner-block decryption-failure proof (`>= delta + 1` of `n_1` `RM(1,7)^5` blocks failing ML decoding with probability `< 2^-129`, `< 2^-192`, and `< 2^-256` across all valid fixed keys and noise triples under an exact uniform random permutation `pi ~ Unif(S_n)` in the `SHAKE256` ROM, built from the triangle weight bound, exact `S_n` orbit-stabilizer fiber bijection, odd-`m` Walsh-Hadamard Parseval all-ones elimination, Local-LYM + 1D Chebyshev NUOD with exact constant `C = 1`, geometric hypergeometric tail bounds, and recursive Pratt/Lucas primality + `GF(2)` cyclotomic irreducibility for `n in {26947, 59083, 98869}`) is mechanized in `4,071` lines of Lean 4.36.0 across 11 modules:
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero floating point.
- `#print axioms` on all headline theorems (`piHqc128_certified`, `piHqc192_certified`, `piHqc256_certified`, and supporting pillars) reports strictly `[propext, Classical.choice, Quot.sound]`.
- Rebuilds from scratch in under 10 seconds with `warningAsError = true`.

### 4. Constant-Time-Designed C11 Reference Engine and Live Benchmarks

We also provide a zero-dependency C11 library (`libpihqc.a`, compiled under `-std=c11 -Wall -Wextra -Werror -O3`, passing ASan/UBSan and a bit-identical portable fallback; constant-time execution is a C source-level design property not yet backed by automated `dudect` or `ctgrind` CI checks) alongside `pi-vault`, a triple-hybrid file sealer pairing the new research construction `pi-HQC-256` with `X25519` and `NIST FIPS 203 ML-KEM-1024` plus `AES-256-GCM` (designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised; `.pivault` stores a stable recipient fingerprint in the clear header and omits sender signatures):
- **Apple M5 Pro (Apple Clang 21.0.0, ARM64 `PMULL` Karatsuba, medians):**
  - `pi-HQC-128`: KeyGen `68.0 us`, Encaps `241.0 us`, Decaps `346.0 us` (`pi`-gen only: `95.0 us`).
  - `pi-HQC-192`: KeyGen `141.0 us`, Encaps `480.5 us`, Decaps `684.0 us` (`pi`-gen only: `170.0 us`).
  - `pi-HQC-256`: KeyGen `270.0 us`, Encaps `841.0 us`, Decaps `1,214.0 us` (`pi`-gen only: `257.0 us`).
- **Live adversarial weak-key validation:** Injecting the exact contiguous-burst and stride-128 keys into live C11 `pi-HQC-128/192/256` across 6,000 KEM runs (`292,000` `RM(1,7)^5` blocks) produces **0 / 6,000 KEM failures** and **0 / 292,000 failed inner blocks**.

### 5. Explicit Scope Boundaries and Request for Cryptanalysis

To maintain strict transparency, our Lean 4 proof certifies worst-case inner-block decryption failure (`< 2^-129 / 2^-192 / 2^-256`) across all valid fixed keys under a uniform random permutation (`SHAKE256` ROM), and explicitly does **not** cover: (i) outer `RS[n_1, k_rs]` Berlekamp-Massey/Chien/Forney algebraic decoding, (ii) C11/JS code correspondence to the Lean 4 model, (iii) computational hardness (`2/3-QCSD-Parity`) or mechanized IND-CPA / `SFO^notperp_m` QROM reductions, or (iv) compiled timing and side-channel behavior (`libpihqc.a` constant-time is a C source-level design property not yet backed by automated `dudect` / `ctgrind` CI checks or binary/assembly auditing, cf. ePrint 2026/693). Neither Paper G nor companion Paper F (pending IACR ePrint submission) has completed independent third-party cryptanalytic or formal-verification audit; we strongly recommend hybrid deployment (`X25519 + FIPS 203 ML-KEM + pi-HQC`) rather than standalone use prior to multi-year public review.

All code (`Apache-2.0 OR MIT`), formal proofs and specifications (`CC0-1.0`), paper (`CC-BY-4.0`), and an irrevocable royalty-free patent non-assertion pledge (NIST PQC and IETF BCP 79 compatible) are published openly via `brave.new`. We would greatly appreciate feedback from the NIST PQC team and the broader code-based cryptography community on:
1. Cryptanalysis of the asymmetric `w_r = w, w_e = 2w` 3-block QCSD parameter regime,
2. Potential consideration of `pi-HQC` as an optional high-assurance zero-weak-key profile alongside standard HQC, and
3. Any subtle edges in the `u`-bound `SFO^notperp_m` QROM reduction or binary constant-time implementation.

Best regards,

Jonas Hertner
`jonashertner@pm.me` | ORCID `0009-0009-4575-8521` | `https://brave.new`
