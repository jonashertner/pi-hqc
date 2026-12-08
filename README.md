# `pi-HQC` and `pi-vault` (`brave.new`)

**Unconditional Worst-Case Zero-Weak-Key Code-Based Key Encapsulation with Machine-Checked Lean 4.36.0 Inner-Block DFR Proofs, Zero-Dependency Constant-Time-Designed C11 Reference Engine, and Triple-Hybrid File Sealer**

- **Project Portal:** [`https://brave.new`](https://brave.new) ([`llms.txt`](https://brave.new/llms.txt) | [`llms-full.txt`](https://brave.new/llms-full.txt) | [`SKILL.md`](SKILL.md) | [`/.well-known/brave-new.json`](https://brave.new/.well-known/brave-new.json))
- **Local AI Agent MCP Server:** [`mcp/pivault-mcp.mjs`](mcp/README.md) (zero npm dependencies, Node.js >= 19, strict `0600` secret isolation, C11 cross-interop verified)
- **Research Paper (Paper G):** [`paper/pi_hqc_paper.pdf`](paper/pi_hqc_paper.pdf) ([LaTeX source](paper/pi_hqc_paper.tex))
- **Technical Specification:** [`docs/PI_HQC_SPEC.md`](docs/PI_HQC_SPEC.md)
- **Standards Drafts:** [NIST PQC Forum Note](docs/standards/NIST_PQC_FORUM_NOTE.md) | [IETF CFRG / LAMPS Draft (`draft-hertner-cfrg-pihqc-00`)](docs/standards/draft-hertner-cfrg-pihqc-00.md)
- **Anti-Capture Governance & Patent Freedom:** [`PATENTS.md`](PATENTS.md) | [`GOVERNANCE.md`](GOVERNANCE.md) | [`SECURITY.md`](SECURITY.md) | [Swiss Nonprofit Statutes Draft](docs/governance/STATUTES_DRAFT_CH.md)

> **Hybrid-First Deployment Notice:** `pi-HQC-256` is a new research construction. Do **not** deploy standalone `pi-HQC` as the sole confidentiality layer prior to multi-year public cryptanalysis. Use **`pi-vault`** today (`X25519 + NIST FIPS 203 ML-KEM-1024 + pi-HQC-256 + AES-256-GCM`), which is **designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised**. See [`SECURITY.md`](SECURITY.md) for custody, cleartext recipient fingerprint, and lack-of-sender-signature notes.

---

## 1. What `pi-HQC` Solves

Post-quantum migration needs a **compact, formally verified, non-lattice KEM** alongside NIST FIPS 203 `ML-KEM`:

- **Classic McEliece** has exact `0` Decryption Failure Rate (DFR) and five decades of cryptanalysis, but its **261 KB to 1.36 MB** public keys exceed TLS 1.3, QUIC, X.509, IKEv2, and embedded HSM budgets.
- **Official NIST HQC** (NIST IR 8545, March 2025) achieves compact keys (`2.2 KB` to `7.2 KB`), but its raw cyclic ring `F_2[X]/(X^n - 1)` lacks an unconditional worst-case DFR proof and admits concrete valid-weight weak keys: in `scripts/raw_hqc_weak_key_demo.py`, one deliberately structured adversarial weight-66 contiguous-burst key in official NIST HQC-128 triggers **`392 / 400` (`98.00%`)** failures (and a stride-128 key triggers `62 / 400 = 15.50%`), compared to **`0 / 400`** failures on typical random keys under honest uniform random noise. Honest HQC `KeyGen` hits such structured keys with negligible probability; the true gain of `pi-HQC` is **eliminating weak-key proof gaps in IND-CCA reductions** and **defending against maliciously chosen keys**.

**`pi-HQC`** closes this gap cleanly at the protocol level with **zero extra ciphertext bytes**:
1. **Public, `u`-Bound Coordinate Permutation (`pi in S_n`):** Both `Encaps` and `Decaps` derive an exact zero-bias partial permutation `pi = UnbiasedFisherYates(SHAKE256("perm" || param_id || u_bytes || salt || ek))` via Lemire's 32-bit rejection algorithm (`range = n - i`, rejection threshold `t = ((2^32 - range) mod range) = 2^32 mod range`, implemented as `(uint32_t)(0U - range) % range`) and mask `v = m * G + Trunc_{n_code}(pi(s * r_2 + e))`. Because `(u_bytes, salt, ek)` is 100% public, `pi` leaks zero secret bits, needs no Benes network, binds `u_bytes` against `salt`-pinning in `SFO^notperp_m`, and preserves an exact 0-bit-loss IND-CPA reduction to parity-constrained `2/3-QCSD-Parity` (`n_code < n`).
2. **Principled `w_r = w, w_e = 2*w` Weight Law & `W_det`-Sized Prime Rings (`ord_n(2) = n - 1`):** Setting `w_r = w, w_e = 2*w` drives the non-uniform 3-block ISD optimum `x^* = (2 w_r - w_e)/(2 w_r + w_e)` to `0`, reducing `W_det = 2*w*w_r + w_e` by `11.2%` while passing all 16 ISD audit checks and strictly beating NIST IR 8545 HQC on every key-recovery and 3-block ciphertext-recovery metric (with 2-block `u`-only security matching key recovery).
3. **100% Pure-Kernel Lean 4.36.0 Inner-Block DFR Verification:** `4,071` LOC across `11` modules certifying ring primality, `orderOf 2 = n - 1`, `GF(2)` cyclotomic irreducibility of `Phi_n(X)`, and worst-case inner-block decryption failure (`>= delta + 1` of `n_1` `RM(1,7)^5` blocks failing ML decoding `< 2^-129 / 2^-192 / 2^-256`) across all valid fixed keys under an exact uniform random permutation (`SHAKE256` ROM), using **strictly `[propext, Classical.choice, Quot.sound]`** (zero `sorry`, zero custom `axiom`, zero `native_decide`). Outer Reed-Solomon decoding, C11/JS code correspondence, computational `2/3-QCSD-Parity` hardness, and compiled timing/side-channel behavior lie outside the Lean 4 proof (Section 5).

---

## 2. Key Comparison Tables

### 2.1 Post-Quantum KEM Landscape (December 2026)

| Scheme | NIST Level | `\|ek\|` (B) | `\|ct\|` (B) | `\|ek\| + \|ct\|` (B) | KR Security (Classical Bit-Ops) | DFR Proof Status | Weak Keys? |
| :--- | :---: | ---: | ---: | ---: | ---: | :--- | :---: |
| ML-KEM-512 (FIPS 203) | L1 | `800` | `768` | `1,568` | ~143 (BKZ) | Avg-case (`~2^-139`) | Negligible |
| Classic McEliece 348864 | L1 | `261,120` | `96` | `261,216` | ~143 (ISD) | Exact `0` (Goppa) | None |
| Official NIST HQC-128 | L1 | `2,241` | `4,433` | `6,674` | `140.1` (BJMM3-D) | Avg-case only | **Yes (`392/400` adv.; `0/400` rand.)** |
| **`pi-HQC-128` (Canonical)** | **L1** | **`3,401`** | **`5,625`** | **`9,026`** | **`143.4`** (BJMM3-D) | **WC inner-blk Lean 4 (`< 2^-129.4`)** | **Zero** |
| ML-KEM-768 (FIPS 203) | L3 | `1,184` | `1,088` | `2,272` | ~207 (BKZ) | Avg-case (`~2^-164`) | Negligible |
| Classic McEliece 460896 | L3 | `524,160` | `156` | `524,316` | ~207 (ISD) | Exact `0` (Goppa) | None |
| Official NIST HQC-192 | L3 | `4,514` | `8,978` | `13,492` | `208.0` (BJMM3-D) | Avg-case only | **Yes** |
| **`pi-HQC-192` (Canonical)** | **L3** | **`7,418`** | **`11,242`** | **`18,660`** | **`211.9`** (BJMM3-D) | **WC inner-blk Lean 4 (`< 2^-192.7`)** | **Zero** |
| ML-KEM-1024 (FIPS 203) | L5 | `1,568` | `1,568` | `3,136` | ~272 (BKZ) | Avg-case (`~2^-174`) | Negligible |
| Classic McEliece 8192128 | L5 | `1,357,824` | `240` | `1,358,064` | ~275 (ISD) | Exact `0` (Goppa) | None |
| Official NIST HQC-256 | L5 | `7,237` | `14,421` | `21,658` | `269.7` (BJMM3-D) | Avg-case only | **Yes** |
| **`pi-HQC-256` (Canonical)** | **L5** | **`12,391`** | **`17,975`** | **`30,366`** | **`273.9`** (BJMM3-D) | **WC inner-blk Lean 4 (`< 2^-256.5`)** | **Zero** |
| **`pi-vault` Triple-Hybrid** | **L5+** | **`14,007`** | **`19,655`** | **`33,662`** | **`>= 273.9`** | **X25519 + FIPS 203 ML-KEM-1024 + `pi-HQC-256`** | **Zero (code)** |

Canonical `pi-HQC` public keys are **70.7x to 109.6x smaller than Classic McEliece** and total handshake bandwidth is only **1.35x to 1.40x official NIST HQC**, passing all 16 ISD audit checks and strictly beating NIST IR 8545 HQC on every key-recovery and 3-block ciphertext-recovery metric (`+3.26` to `+4.22` bits on BJMM-d3-DOOM). For `pi-vault`, `pi-HQC-256` is a new research construction paired with `X25519` and `NIST FIPS 203 ML-KEM-1024`, designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised.

### 2.2 Canonical Parameter Sets (`m = 5`, `RM(1, 7)^5`, `n_2 = 640`)

| Parameter Set | `n` (Prime, `ord_n(2)=n-1`) | `n_1` | `k_rs` | `delta` | `n_code` | `w = w_r` | `w_e` | `W_det` | Exact WC DFR | Lean 4 Kernel Bound |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`pi-HQC-128`** | `26947` (`2*3^3*499 + 1`) | `28` | `16` | `6` | `17920` | `67` | `134` | `9112` | `2^-129.4367` | `< 2^-129` (`piHqc128_certified`) |
| **`pi-HQC-192`** | `59083` (`2*3*43*229 + 1`) | `48` | `24` | `12` | `30720` | `101` | `202` | `20604` | `2^-192.7537` | `< 2^-192` (`piHqc192_certified`) |
| **`pi-HQC-256`** | `98869` (`2^2*3*7*11*107 + 1`) | `70` | `32` | `19` | `44800` | `132` | `264` | `35112` | `2^-256.5813` | `< 2^-256` (`piHqc256_certified`) |

### 2.3 Measured Benchmarks (Apple M5 Pro, Apple Clang 21.0.0, `-O3 -mcpu=native`)

| Parameter Set | Backend | `KeyGen` Median | `Encaps` Median | `Decaps` Median | `pi`-Gen Only |
| :--- | :--- | ---: | ---: | ---: | ---: |
| **`pi-HQC-128`** | ARM64 `PMULL` Karatsuba | **`68.0 us`** | **`241.0 us`** | **`346.0 us`** | `95.0 us` |
| **`pi-HQC-192`** | ARM64 `PMULL` Karatsuba | **`141.0 us`** | **`480.5 us`** | **`684.0 us`** | `170.0 us` |
| **`pi-HQC-256`** | ARM64 `PMULL` Karatsuba | **`270.0 us`** | **`841.0 us`** | **`1,214.0 us`** | `257.0 us` |
| `pi-HQC-128` | Portable C11 (zero SIMD) | `516.0 us` | `1,137.0 us` | `1,693.0 us` | `94.0 us` |
| `pi-HQC-192` | Portable C11 (zero SIMD) | `1,749.0 us` | `3,700.5 us` | `5,515.0 us` | `166.0 us` |
| `pi-HQC-256` | Portable C11 (zero SIMD) | `3,639.0 us` | `7,579.0 us` | `11,327.5 us` | `251.5 us` |

- **Live Weak-Key Survival (C11 `test_pihqc`):** **6,000 / 6,000 (100.00%)** survival and **0 / 292,000** failed `RM(1,7)^5` blocks across contiguous-burst (`x_i = y_i = i`) and stride-128 (`x_i = y_i = 128*i mod n`) keys on all three security levels.
- **`pi-vault` End-to-End 10 MiB File Sealing (Apple M5 Pro):** **`9.70 ms` (`1,030.6 MiB/s`)** encrypt, **`9.54 ms` (`1,048.7 MiB/s`)** decrypt, bit-exact SHA-256 from `0 B` to `10 MiB`, and **8/8** adversarial tamper rejections with zero partial output left on disk.

---

## 3. Repository Layout

```text
pi-hqc/
  README.md                                 This overview
  SKILL.md                                  Portable AI agent skill for pi-vault & pi-HQC
  LICENSE-APACHE                            Apache License 2.0 (code)
  LICENSE-MIT                               MIT License (code)
  LICENSE-CC0                               CC0 1.0 Universal (Lean 4 proofs, spec, KATs)
  PATENTS.md                                Irrevocable royalty-free patent non-assertion pledge
  SECURITY.md                               Hybrid-first guidance, disclosure, bounty charter
  GOVERNANCE.md                             Golden Separation Rule & anti-capture invariants
  CITATION.cff / .zenodo.json               Academic citation and archival metadata
  .github/workflows/ci.yml                  Reproducible CI (C11 + MCP + Python + Lean 4.36.0)
  lean/                                     4,071-LOC pure-kernel Lean 4.36.0 formalization (11 modules)
  c/                                        Zero-dependency C11 libpihqc.a + pi-vault CLI + tests
  mcp/                                      Zero-dependency Node.js stdio MCP server + C11 interop tests
  paper/                                    Paper G (pi_hqc_paper.tex + blank-metadata pi_hqc_paper.pdf)
  docs/
    PI_HQC_SPEC.md                          Complete locked specification & hostile audit
    standards/
      NIST_PQC_FORUM_NOTE.md                Draft technical note for NIST PQC Forum
      draft-hertner-cfrg-pihqc-00.md        Draft IETF CFRG/LAMPS Internet-Draft skeleton
    governance/
      STATUTES_DRAFT_CH.md                  Bilingual CH/EN draft statutes (Verein Brave New Cryptography)
  scripts/
    optimize_pihqc_params.py                Exact-Fraction DFR & 16-metric ISD auditor
    certify_primes.py                       Recursive Pratt/Lucas primitive-root-2 certifier
    raw_hqc_weak_key_demo.py                Reproducible 98.0% weak-key collapse in raw NIST HQC-128
  packaging/
    Formula/pi-vault.rb                     Homebrew formula template
```

---

## 4. One-Command Local Verification

### 4.1 Verify C11 Reference Library, Weak-Key Survival, ASan/UBSan, and `pi-vault`
```bash
(cd c && make clean && make test && make test-portable && make test-asan)
```
*(Requires a C11 compiler; `pi-vault` requires OpenSSL >= 3.5 for FIPS 203 `ML-KEM-1024`. Standalone `libpihqc.a` and `test_pihqc` have zero external dependencies.)*

### 4.2 Verify `pi-vault` Triple-Hybrid CLI
```bash
cd c && make pi-vault
./pi-vault keygen  -o alice
./pi-vault encrypt -r alice.pub -i ../paper/pi_hqc_paper.pdf -o paper.pivault
./pi-vault inspect -i paper.pivault
./pi-vault decrypt -k alice.sec -i paper.pivault -o restored.pdf
```

### 4.3 Verify Lean 4.36.0 Pure-Kernel Proofs and Axiom Footprint
```bash
(cd lean && lake build && lake env lean --stdin << 'EOF'
import PiHqc
#print axioms PiHqc.piHqc_decaps_error_cancel
#print axioms PiHqc.piHqc_error_weight_le
#print axioms PiHqc.permProb_pushforward_eq_weightSliceProb
#print axioms PiHqc.nuod_finset_disjoint_monotone
#print axioms PiHqc.all_ones_elim_odd_m
#print axioms PiHqc.piHqc_unconditional_mlDecoder_dfr
#print axioms PiHqc.piHqc128_certified
#print axioms PiHqc.piHqc192_certified
#print axioms PiHqc.piHqc256_certified
EOF
)
```
Expected result: `Build completed successfully`, `0` errors, `0` warnings, and every theorem reports strictly `[propext, Classical.choice, Quot.sound]`.

### 4.4 Verify Python Exact-Rational Scripts
```bash
python3 scripts/certify_primes.py
python3 scripts/optimize_pihqc_params.py
python3 scripts/raw_hqc_weak_key_demo.py
```

### 4.5 Verify Zero-Dependency Local MCP Server (`pivault-mcp`) & C11 Interop
```bash
node mcp/test_mcp.mjs
```
Spawns `mcp/pivault-mcp.mjs` over real `stdio`, runs all 5 tools and 3 resources, verifies `0600` `.sec` permissions and zero secret leakage in `stdout`, verifies 1-bit tamper rejection leaves zero partial output, and proves bidirectional bit-exact interop with native C11 `pi-vault`. See [`mcp/README.md`](mcp/README.md) for 10-second setup snippets for Antigravity, Claude Code/Desktop, Cursor, and Codex.

---

## 5. Honest Scientific Caveats and Scope Boundaries

We explicitly flag five boundaries outside our current Lean 4 and C11 formal guarantees (detailed further in Paper G, Section 7.1, and [`SECURITY.md`](SECURITY.md)):
1. **Exact Lean 4 Proof Scope vs. Outer Reed-Solomon Decoder:** Lean 4 proves ring primality, `orderOf 2 = n - 1`, `GF(2)` cyclotomic irreducibility, and worst-case inner-block decryption failure (`>= delta + 1` of `n_1` `RM(1,7)^5` blocks failing ML decoding with probability `< 2^-129 / 2^-192 / 2^-256`) across all valid fixed keys under an exact uniform random permutation (`SHAKE256` ROM). Mechanizing the outer `RS[n_1, k_rs]` Berlekamp-Massey/Chien/Forney algebraic decoder over `GF(256)` lies outside the Lean proof.
2. **C11 / JS Code Correspondence:** Neither the C11 library (`c/`) nor the JavaScript implementation (`mcp/crypto-engine.mjs`) is formally proved equivalent to the Lean 4 model, and instantiating `Unif(S_n)` via `SHAKE256` is an explicit Random Oracle Model assumption outside Lean 4.
3. **Computational Hardness & QROM FO Reductions:** Computational hardness (`2/3-QCSD-Parity`) and the human game-hopping IND-CPA and `u`-bound `SFO^notperp_m` ROM/QROM reductions in Paper G are outside Lean 4.
4. **Compiled Binary Timing & Side Channels:** Constant-time execution in `libpihqc.a` is a **C source-level design property** (passing `-Werror` and ASan/UBSan) that is **not yet backed by automated `dudect` or `ctgrind` CI checks**, compiled binary/assembly verification against compiler-reintroduced branches (cf. ePrint 2026/693), or physical EM/power masking.
5. **`.pivault` Custody, Metadata & External Review Status:** `pi-HQC-256` is a new research construction paired with `X25519 + NIST FIPS 203 ML-KEM-1024` in `pi-vault` (designed to remain confidential if two of the three key-establishment algorithms break, provided the third, keys, and devices remain uncompromised). The `.pivault` header stores a **stable recipient key fingerprint (`pk_hash`) in the clear** (no recipient anonymity across files) and includes **no sender signature** (AEAD authenticates ciphertext integrity, not sender identity). Neither Paper G nor companion Paper F (pending IACR ePrint submission / open external submissions) has completed independent third-party audit; use hybrid mode (`pi-vault` or `X25519 + ML-KEM + pi-HQC`) while multi-year public cryptanalysis proceeds.

---

## 6. Licensing, Patent Freedom, and Citation

- **Code (`c/`, `mcp/`, `scripts/`, `packaging/`):** Dual-licensed under [`LICENSE-APACHE`](LICENSE-APACHE) (Apache-2.0) **OR** [`LICENSE-MIT`](LICENSE-MIT) (MIT), at your option.
- **Formal Proofs, Specification & KATs (`lean/`, `docs/PI_HQC_SPEC.md`, test vectors):** Dedicated to the public domain under [`LICENSE-CC0`](LICENSE-CC0) (CC0 1.0 Universal; Apache-2.0 also remains available where referenced in legacy Lean file headers).
- **Paper Prose (`paper/`):** Creative Commons Attribution 4.0 International (CC-BY-4.0).
- **Patents:** Covered by the irrevocable, worldwide, royalty-free patent non-assertion pledge in [`PATENTS.md`](PATENTS.md) (IETF BCP 79 / RFC 8179 and NIST PQC compatible).
- **Companion Work & Related Prior Art:** Companion Paper F (`hqc-dfr-lean`, Zenodo DOI `10.5281/zenodo.24956847`, pending IACR ePrint submission) formalizes average-case symmetric HQC DFR and documents the raw-cyclic CSR gap resolved by `pi-HQC` in Paper G. Anthropic's November 30, 2026 galactic lattice quantum algorithm formalization cited in Paper G is published at `https://github.com/anthropics/formal-math` (`lattices/`). See [`CITATION.cff`](CITATION.cff) for BibTeX/CFF citation details.
