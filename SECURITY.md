# Security Policy, Hybrid-First Deployment Guidance, and Open Cryptanalysis Bounty Charter

**Project:** `pi-HQC` and `pi-vault` (`brave.new`)
**Security Contact:** `jonashertner@pm.me` (encrypted contact preferred once public PGP/pi-vault keys are published at `brave.new`)

---

## 1. Hybrid-First Deployment Guidance (Mandatory Engineering Policy)

**DO NOT deploy standalone `pi-HQC` as the sole confidentiality mechanism for high-value production data prior to multi-year public cryptanalysis.**

Although `pi-HQC` builds directly on the Hamming Quasi-Cyclic (HQC) hardness assumptions selected by NIST (NIST IR 8545) and provides a pure-kernel Lean 4.36.0 proof of worst-case inner-block decryption failure (`>= delta + 1` of `n_1` `RM(1,7)^5` blocks failing ML decoding `< 2^-129 / 2^-192 / 2^-256` across all valid fixed keys under a uniform random permutation in the `SHAKE256` ROM), `pi-HQC-256` is a **new research construction** and prudent cryptographic engineering requires layered defense while new protocol profiles undergo independent peer review and public cryptanalysis:

- **Recommended Today for File Archival and Long-Term Secrets:** Use **`pi-vault`**, which pairs the new research construction `pi-HQC-256` with `X25519` and `NIST FIPS 203 ML-KEM-1024` via a domain-separated SHA3-512 combiner (`X25519 + FIPS 203 ML-KEM-1024 + pi-HQC-256 + AES-256-GCM`). **`pi-vault` is designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised.**
- **Recommended Today for Experimental Protocol Prototyping (TLS 1.3 / QUIC / IKEv2):** Pair `pi-HQC-128` or `pi-HQC-192` in a hybrid combiner alongside `X25519` and `ML-KEM-768` (FIPS 203).
- **Standalone Deployment Readiness Gate:** Standalone deployment should wait for multi-year public cryptanalysis of the `w_r = w, w_e = 2*w` weight ratio, the `u`-bound permutation QROM reduction, and independent side-channel audits of compiled binaries across target architectures.

### 1.1 Honest Weak-Key Threat Context (`392 / 400` vs. `0 / 400`)
In `scripts/raw_hqc_weak_key_demo.py`, one deliberately structured adversarial valid-weight key (contiguous-burst `x_i = y_i = i`) triggers **`392 / 400` (`98.00%`)** decryption failures in raw cyclic official NIST HQC-128 (and a stride-128 key triggers `62 / 400 = 15.50%`), compared to **`0 / 400`** failures on typical random keys under honest random encapsulation noise. Honest NIST HQC `KeyGen` hits such structured keys with negligible probability. The true security gain of `pi-HQC` is **eliminating weak-key proof gaps in IND-CCA reductions** (without weak-key filtering or unproved raw-cyclic independence assumptions) and **defending unconditionally against maliciously chosen keys**.

### 1.2 `.pivault` Custody, Metadata, and Authentication Notes
- **Stable Cleartext Recipient Fingerprint:** The `.pivault` container header stores `pk_hash = SHA3-256(raw_pk)` (32 bytes at offset `16`) **in the clear**. Observers can link multiple `.pivault` containers addressed to the same recipient public key; `.pivault` does not provide recipient anonymity.
- **No Sender Signature:** `.pivault` provides authenticated confidentiality under the ephemeral shared secret (detecting header or payload tampering), **not** sender authentication or non-repudiation. Anyone holding a recipient's `.pub` file can create a valid `.pivault` file addressed to that recipient; users requiring sender authentication must sign separately.
- **Key and Endpoint Custody:** Keep `.sec` files strictly isolated (POSIX mode `0600`). Hybrid key establishment cannot protect plaintext if secret keys or host devices are compromised.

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

To prevent any false sense of security, we explicitly delineate what is inside vs. outside our current Lean 4 and C11 formal guarantees (see also Paper G, Section 7.1). **Inside Lean 4:** ring primality, `ord_n(2) = n - 1`, `GF(2)` cyclotomic irreducibility, and worst-case inner-block decryption failure (`>= delta + 1` of `n_1` `RM(1, 7)^5` blocks failing ML decoding `< 2^-129 / 2^-192 / 2^-256`) across all valid fixed keys and noise triples under an exact uniform random permutation `pi ~ Unif(S_n)` (modeled via `SHAKE256` in the ROM). **Outside Lean 4 and current CI verification:**

1. **Outer Reed-Solomon Algebraic Decoder:** Mechanizing the algebraic correctness of the shortened `RS[n_1, k_rs]` Berlekamp-Massey / Chien / Forney decoder over `GF(256)` lies outside the Lean 4 proof (currently verified empirically across 1,500 randomized trials up to exact radius `delta`).
2. **C11 / JavaScript Code Correspondence and `SHAKE256` ROM Assumption:** Neither the C11 implementation (`c/`) nor the JavaScript implementation (`mcp/crypto-engine.mjs`) is formally proved equivalent to the Lean 4 specification, and instantiating `Unif(S_n)` via `SHAKE256` is an explicit ROM assumption outside Lean 4.
3. **Computational Hardness (`2/3-QCSD-Parity`) and Mechanized QROM FO Reduction:** Computational hardness of `2/3-QCSD-Parity` and the IND-CPA / salted Fujisaki-Okamoto (`SFO^notperp_m`) IND-CCA2 / QROM reductions are established by human game-hopping proofs in Paper G (Section 3.5); full machine-checked verification in Lean 4 or EasyCrypt remains future work.
4. **Compiled Binary Timing and Physical Side Channels:** Constant-time execution in `libpihqc.a` (`c/`) is a **C source-level design property** (branchless masks, no secret-indexed lookups, passing `-Werror` and ASan/UBSan) that is **not yet backed by automated `dudect` or `ctgrind` CI checks**. As demonstrated for optimized HQC in ePrint 2026/693, aggressive compiler optimizers can reintroduce secret-dependent control flow in compiled assembly. High-threat deployments require automated timing checks (`dudect`, `ctgrind`), binary-level verification (`ct-verif`, assembly inspection), and physical power/EM masking.
5. **External Dependencies and `.pivault` Format Boundaries:** While `libpihqc.a` has zero external dependencies, the `pi-vault` CLI links system OpenSSL `libcrypto` (OpenSSL 3.5+ / 4.x) for `X25519`, `ML-KEM-1024`, and `AES-256-GCM`. Security of those primitives depends on the host OpenSSL build. As noted in Section 1.2, `.pivault` stores a stable cleartext recipient fingerprint (`pk_hash`) in the header and includes no sender signature.
6. **External Audit Status:** Neither Paper G nor companion external submissions (such as Paper F's pending IACR ePrint submission or open community pull requests) represents a completed independent third-party cryptanalytic or formal-verification audit.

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
