# Security Policy, Hybrid-First Deployment Guidance, and Open Cryptanalysis Bounty Charter

**Project:** `pi-HQC` and `pi-vault` (`brave.new`)
**Security Contact:** `jonashertner@pm.me` (encrypted contact preferred once public PGP/pi-vault keys are published at `brave.new`)

---

## 1. Hybrid-First Deployment Guidance (Mandatory Engineering Policy)

**DO NOT deploy standalone `pi-HQC` as the sole confidentiality mechanism for high-value production data prior to multi-year public cryptanalysis.**

Although `pi-HQC` builds directly on the mature Hamming Quasi-Cyclic (HQC) hardness assumptions selected by NIST (NIST IR 8545) and provides a 100% pure-kernel Lean 4.36.0 proof of unconditional worst-case zero-weak-key Decryption Failure Rate (`< 2^-129.43 / 2^-192.75 / 2^-256.58`), prudent cryptographic engineering requires layered defense while new protocol profiles undergo independent peer review and public cryptanalysis:

- **Recommended Today for File Archival and Long-Term Secrets:** Use **`pi-vault`**, which combines three independent cryptographic hardness assumptions via a domain-separated SHA3-512 combiner (`X25519 + NIST FIPS 203 ML-KEM-1024 + pi-HQC-256 + AES-256-GCM`). Security holds as long as **any one** of the three KEMs remains unbroken.
- **Recommended Today for Experimental Protocol Prototyping (TLS 1.3 / QUIC / IKEv2):** Pair `pi-HQC-128` or `pi-HQC-192` in a hybrid combiner alongside `X25519` and `ML-KEM-768` (FIPS 203).
- **Standalone Deployment Readiness Gate:** Standalone deployment should wait for multi-year public cryptanalysis of the `w_r = w, w_e = 2*w` weight ratio, the `u`-bound permutation QROM reduction, and independent side-channel audits of compiled binaries across target architectures.

---

## 2. Responsible Vulnerability Disclosure

We welcome and actively reward responsible disclosure of cryptographic attacks, formal-proof soundness bugs, implementation vulnerabilities, and side-channel leaks.

### How to Report
- Send a clear technical report (including reproduction steps, proof-of-concept code, or Lean 4 counterexample) to **`jonashertner@pm.me`** with subject line `[SECURITY][pi-HQC] <brief summary>`.
- Please avoid publicly disclosing exploitable implementation vulnerabilities in `c/` or `pi-vault` before coordinated remediation.
- **Mathematical cryptanalysis and formal-specification findings** may be discussed openly at the researcher's discretion or coordinated privately for simultaneous publication; we commit never to suppress or delay legitimate cryptanalysis.

### Response Targets
- **Acknowledgment:** Within 48 hours.
- **Initial Technical Triage:** Within 5 business days.
- **Coordinated Disclosure Window:** Default 90 days (shorter if mutually agreed or for active exploitation).

---

## 3. Honest Known Scope Boundaries

To prevent any false sense of security, the following four boundaries are explicitly **outside** our current Lean 4 and C11 formal guarantees (see also Paper G, Section 7.1):

1. **Outer Reed-Solomon Algebraic Decoder:** The Lean 4 library (`lean/`) proves unconditionally that the probability of at least `delta + 1` inner `RM(1, 7)^5` blocks failing ML decoding is strictly below `2^-129 / 2^-192 / 2^-256`. Mechanizing the algebraic correctness of the shortened `RS[n_1, k_rs]` Berlekamp-Massey / Chien / Forney decoder over `GF(256)` is an open follow-up milestone (currently verified empirically across 1,500 randomized trials up to exact radius `delta`).
2. **Mechanized QROM FO Reduction:** IND-CPA and salted Fujisaki-Okamoto (`SFO^notperp_m`) IND-CCA2 / QROM reductions are established by human game-hopping proofs in Paper G (Section 3.5); full machine-checked QROM verification in Lean 4 or EasyCrypt remains future work.
3. **Compiler-Induced and Physical Side Channels:** The C11 reference library (`c/`) enforces strict source-level constant-time discipline and passes `-Werror` plus ASan/UBSan. However, as demonstrated for optimized HQC in ePrint 2026/693, aggressive compiler optimizers can reintroduce secret-dependent control flow in compiled assembly. High-threat deployments require binary-level constant-time verification (`ct-verif`, `dudect`, assembly inspection) and physical power/EM masking.
4. **External Dependencies in `pi-vault`:** While `libpihqc.a` has zero external dependencies, the `pi-vault` CLI links system OpenSSL `libcrypto` (OpenSSL 3.5+ / 4.x) for `X25519`, `ML-KEM-1024`, and `AES-256-GCM`. Security of those primitives depends on the host OpenSSL build.

---

## 4. Open Cryptanalysis & Soundness Bounty Program Charter (`brave.new`, Draft v1.0)

> **Status:** DRAFT CHARTER. Formal payout schedules and escrowed funding tiers will be published upon incorporation and funding of Verein Brave New Cryptography (`brave.new`). All valid scientific findings submitted prior to formal escrow activation are publicly credited in our Hall of Fame and prioritized for retroactive grant recognition where funds permit.

The `brave.new` initiative believes cryptographic trust is earned by **inviting hostile attack**, never by marketing claims. Once capitalized by Verein Brave New Cryptography, the Open Cryptanalysis & Soundness Bounty Program will cover five explicit target classes:

| Tier | Target Class | Qualifying Finding |
| :--- | :--- | :--- |
| **Tier S (Critical Mathematical / Proof Break)** | Lean 4 soundness or worst-case DFR falsification | Any proof of `False` or non-standard axiom leakage in `lean/`, any vacuity/specification mismatch invalidating `piHqc{128,192,256}_certified`, or any concrete `(x, y, r_1, r_2, e)` violating the worst-case DFR bound over exact `Unif(S_n)`. |
| **Tier A (Cryptanalytic Break)** | Classical or quantum attack on `pi-HQC` | Any key-recovery or ciphertext-recovery attack lowering concrete classical or quantum security of canonical `pi-HQC-128/192/256` below NIST Category 1/3/5 targets, or breaking the `u`-bound `SFO^notperp_m` CCA reduction. |
| **Tier B (Critical Implementation Vulnerability)** | C11 memory safety, logic bug, or `pi-vault` break | Any exploitable memory corruption, nonce reuse, AEAD authentication bypass, malformed-ciphertext acceptance bug, or `pi` sampling bias in `c/` or `pi-vault`. |
| **Tier C (Side-Channel / Constant-Time Leakage)** | Secret-dependent timing or cache behavior | Any reproducible secret-dependent branch, secret-dependent memory access, or statistically verified timing leak (`dudect` / binary audit) in `libpihqc.a` under standard Clang/GCC `-O2`/`-O3` compilation. |
| **Tier D (Formal Verification & Tooling Improvements)** | Expanding the TCB boundary | Machine-checked Lean 4 formalization of the outer `RS[n_1, k_rs]` decoder, mechanized QROM reduction, or verified C-to-Lean correspondence. |

### Public Transparency Commitment
Every confirmed break, regression, or scope revision will be published promptly in this repository's security advisories and changelog, with full attribution to the discoverer (or pseudonym, if requested).
