# Governance and Anti-Capture Architecture (`brave.new`)

**Project:** `pi-HQC` and `pi-vault`
**Stewardship Target:** Verein Brave New Cryptography (Swiss public-interest association under Art. 60-79 ZGB; draft statutes in `docs/governance/STATUTES_DRAFT_CH.md`)

---

## 1. The Golden Separation Rule

Cryptographic public goods fail when a single commercial company controls the specification, patents, formal proofs, and security messaging. `brave.new` is architected from day one around the **Golden Separation Rule**:

1. **The Public Core Belongs Permanently to the Commons:**
   - The mathematical specifications (`docs/PI_HQC_SPEC.md`, IETF/NIST standards drafts),
   - the Lean 4 machine-checked proofs (`lean/`),
   - the reference C11 library and `pi-vault` CLI (`c/`),
   - the Known-Answer Test vectors and verification scripts (`scripts/`), and
   - the patent non-assertion pledge (`PATENTS.md`)
   are permanently open, royalty-free, and structurally immune to relicensing or enclosure.
2. **Nonprofit Stewardship (Verein Brave New Cryptography):**
   - Standards advocacy, formal-verification maintenance, reproducible CI infrastructure, educational publications, and the Open Cryptanalysis & Soundness Bounty Program are governed by an independent Swiss nonprofit association (`Verein` under Art. 60-79 ZGB) pursuing strictly charitable/public-interest (`gemeinnützig`) goals.
   - No individual founder, sponsor, or commercial company may extract profit distributions from the association, assert private patent claims over its standards, or veto the publication of cryptanalytic breaks.
3. **Strict Structural Separation from Any Commercial Operating Entity:**
   - Any commercial enterprise building enterprise integrations, hardware HSM support, managed PKI services, or commercial SLAs atop `pi-HQC` or `pi-vault` must operate as a legally and financially separate entity on strictly arm's-length terms.
   - Commercial sponsors receive zero special governance votes, zero advance suppression rights over vulnerability disclosures, and zero proprietary access to private extensions of the core protocol.

---

## 2. Permanent Anti-Capture Guardrails

The following five invariants are non-negotiable across all future releases of this repository:

1. **Irrevocable Open Licensing:** Core code remains dual-licensed under Apache-2.0 OR MIT (`LICENSE-APACHE`, `LICENSE-MIT`). Formal Lean 4 proofs, specifications, and KAT vectors remain dedicated under CC0 1.0 Universal (`LICENSE-CC0`). Authored paper prose remains under CC-BY-4.0. No Contributor License Agreement (CLA) allowing proprietary relicensing will ever be imposed.
2. **Zero-Patent Commitment:** All specifications and implementations remain covered by the irrevocable royalty-free patent non-assertion pledge in `PATENTS.md` (IETF BCP 79 / RFC 8179 and NIST PQC compatible).
3. **Reproducible Verification Gate:** Every modification to `lean/` or `c/` must pass automated CI checks verifying:
   - `lake build` with `warningAsError = true`, zero `sorry`, zero custom `axiom`, zero `native_decide`, and `#print axioms` restricted strictly to `[propext, Classical.choice, Quot.sound]`;
   - C11 compilation under `-std=c11 -Wall -Wextra -Werror`, portable fallback parity, ASan/UBSan cleanliness, and the full `pi-vault` adversarial tamper suite.
4. **Scientific Integrity & Hostile-Audit Mandate:** Unfavorable cryptanalytic findings, side-channel discoveries, and scope limitations must be documented prominently in `SECURITY.md` and release notes. Marketing language must never overstate formal-verification boundaries.
5. **Open Standards Priority:** Consensus decisions by NIST, IETF (CFRG/LAMPS/TLS/IPSECME), or ISO/IEC working groups regarding wire encodings, domain-separation labels, or parameter revisions take precedence for standardized profiles, tracked transparently through versioned specification drafts.

---

## 3. Decision-Making & Contribution Model

### Current Stage (v1.0.0 Founding Stewardship)
- **Lead Author & Maintainer:** Jonas Hertner (`jonashertner@pm.me`, ORCID `0009-0009-4575-8521`).
- **Open Peer Review:** All technical proposals, specification revisions, Lean 4 proof extensions, and C11 patches are reviewed publicly via pull requests and tracked against deterministic verification scripts.

### Transition to Multi-Maintainer Nonprofit Governance
Upon formal incorporation of **Verein Brave New Cryptography** (see `docs/governance/STATUTES_DRAFT_CH.md`), repository stewardship transitions to a multi-party Technical Steering Committee appointed under the association's statutes, featuring:
- At least three independent cryptographic/formal-verification maintainers (no single employer holding a majority),
- Public RFC-style change control for any wire-format or parameter change,
- Signed release tags and reproducible build checksums, and
- Transparent annual reporting of bounty grants and audit expenditures.
