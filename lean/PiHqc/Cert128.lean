module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PiHqc.MasterTheorem
public import PiHqc.HypergeomCert
public import PiHqc.PrattPrimality

import Mathlib.Tactic.NormNum

/-!
# PiHqc.Cert128: End-to-End Unconditional Pure-Kernel Certificate for `pi-HQC-128`

Certifies the locked canonical NIST Level-1 parameter set `pi-HQC-128`:
- Ring: `F_2[X] / (X^26947 - 1)` (`n = 26947`, `26946 = 2 * 3^3 * 499`, primitive root `2`,
  irreducible `Φ_26947(X)` over `ZMod 2`).
- Code: `RS[28, 16]` (`n1 = 28, delta = 6, delta + 1 = 7`) concatenated with `RM(1, 7)^5`
  (`m = 5, n_code = 17920 <= 26947`).
- Weights: `w = 67, wr = 67, we = 134`, giving deterministic worst-case error weight
  `W_det = 2 * 67 * 67 + 134 = 9112`.
- Certified DFR: `< 2^-129` (and `< 2^-128`) unconditionally for EVERY intra-block coordinate
  layout `eB`, EVERY secret key `(x, y)`, EVERY noise triple `(r1, r2, e)`, EVERY transmitted
  outer codeword `cw`, and EVERY deterministic ML tie-breaker `tieRank`, both for the strictly
  stronger worst-case tie-failure event (`outerDecodeFail`) and for actual ML decoding
  (`outerMLDecodeFail`).
-/

@[expose] public section

namespace PiHqc

/-- Canonical contiguous `RM(1, 7)^5` blocks for `pi-HQC-128` (`28` blocks of `640` bits). -/
def piHqc128Blocks : Fin 28 → Finset (Fin 26947) :=
  contiguousBlocks 26947 28 5 (by omega)

/-- Canonical `RM(1, 7)^5` coordinate maps for `pi-HQC-128`. -/
noncomputable def piHqc128BlocksEquiv (j : Fin 28) : piHqc128Blocks j ≃ Fin 5 × RM7Domain :=
  contiguousBlocksEquiv 26947 28 5 (by omega) j

/-- Exact pure-kernel dyadic block-failure bound for `pi-HQC-128`:
`254 * hypergeomTailProb 26947 9112 320 160 ≤ 1601 / 2^32`. -/
theorem piHqc128_p_blk_le :
    254 * hypergeomTailProb 26947 9112 320 160 ≤ (1601 : ℚ) / ((2 ^ 32 : ℕ) : ℚ) :=
  cert_p_blk_dyadic (n := 26947) (W := 9112) (d := 320) (t := 160) (A := 1601) (B := 32)
    (depth := 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Exact pure-kernel binomial value `Nat.choose 28 7 = 1184040`. -/
theorem piHqc128_choose_28_7 : Nat.choose 28 7 = 1184040 :=
  choose_eq_of_rangeProdAux (depth := 3) (N := 28) (K := 7) (C := 1184040)
    (by omega) (by omega) (by decide)

/-- **Tight Worst-Case Tie-Failure `pi-HQC-128` Theorem (`< 2^-129`, Any Intra-Block Layout):**
For EVERY intra-block layout `eB` and EVERY `(x, y, r1, r2, e)` with weights
`≤ (67, 67, 67, 67, 134)`, the strictly stronger worst-case tie-failure probability
(`outerDecodeFail`, where every tie on every block counts as a failure) over
`pi ∼ Unif(S_26947)` is strictly below `1 / 2^129`. -/
theorem piHqc128_unconditional_worstCase_dfr_lt_129
    (eB : (j : Fin 28) → piHqc128Blocks j ≃ Fin 5 × RM7Domain)
    (x y r1 r2 e : PolyRing 26947)
    (hx : polyWeight x ≤ 67) (hy : polyWeight y ≤ 67)
    (hr1 : polyWeight r1 ≤ 67) (hr2 : polyWeight r2 ≤ 67)
    (he : polyWeight e ≤ 134) :
    permProb (fun pi : Equiv.Perm (Fin 26947) =>
        outerDecodeFail piHqc128Blocks (fun j => rmBlockFail 5 (eB j)) 7
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) <
      (1 : ℚ) / (2 ^ 129 : ℚ) := by
  have hmain := piHqc_unconditional_worstCase_dfr (n := 26947) (w := 67) (wr := 67) (we := 134)
    (n1 := 28) (delta := 6) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc128Blocks (contiguousBlocks_disjoint 26947 28 5 (by omega)) eB
  have hcert := cert_outer_dfr_lt (n := 26947) (W := 9112) (d := 320) (t := 160)
    (n1 := 28) (s := 7) (A := 1601) (B := 32) (C := 1184040) (lam := 129)
    piHqc128_p_blk_le piHqc128_choose_28_7 (by omega) (by decide)
  exact hmain.trans_lt hcert

/-- **Worst-Case Tie-Failure `pi-HQC-128` Theorem (`< 2^-128`, Any Intra-Block Layout):** -/
theorem piHqc128_unconditional_worstCase_dfr_lt
    (eB : (j : Fin 28) → piHqc128Blocks j ≃ Fin 5 × RM7Domain)
    (x y r1 r2 e : PolyRing 26947)
    (hx : polyWeight x ≤ 67) (hy : polyWeight y ≤ 67)
    (hr1 : polyWeight r1 ≤ 67) (hr2 : polyWeight r2 ≤ 67)
    (he : polyWeight e ≤ 134) :
    permProb (fun pi : Equiv.Perm (Fin 26947) =>
        outerDecodeFail piHqc128Blocks (fun j => rmBlockFail 5 (eB j)) 7
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) <
      (1 : ℚ) / (2 ^ 128 : ℚ) :=
  (piHqc128_unconditional_worstCase_dfr_lt_129 eB x y r1 r2 e hx hy hr1 hr2 he).trans (by norm_num)

/-- **Tight End-to-End `pi-HQC-128` ML Decoder Theorem (`< 2^-129`):**
For EVERY `(x, y, r1, r2, e)` with weights `≤ (67, 67, 67, 67, 134)`, EVERY transmitted
outer codeword `cw`, and EVERY deterministic ML tie-breaker `tieRank`, the exact `pi-HQC-128`
ML decoding failure probability over `pi ∼ Unif(S_26947)` is strictly below `1 / 2^129`. -/
theorem piHqc128_unconditional_mlDecoder_dfr_lt_129
    (x y r1 r2 e : PolyRing 26947)
    (hx : polyWeight x ≤ 67) (hy : polyWeight y ≤ 67)
    (hr1 : polyWeight r1 ≤ 67) (hr2 : polyWeight r2 ≤ 67)
    (he : polyWeight e ≤ 134)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 28 → RMBlockMsg) :
    permProb (fun pi : Equiv.Perm (Fin 26947) =>
        outerMLDecodeFail piHqc128Blocks piHqc128BlocksEquiv tieRank cw 7
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) <
      (1 : ℚ) / (2 ^ 129 : ℚ) := by
  have hmain := piHqc_unconditional_mlDecoder_dfr (n := 26947) (w := 67) (wr := 67) (we := 134)
    (n1 := 28) (delta := 6) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc128Blocks (contiguousBlocks_disjoint 26947 28 5 (by omega))
    piHqc128BlocksEquiv tieRank cw
  have hcert := cert_outer_dfr_lt (n := 26947) (W := 9112) (d := 320) (t := 160)
    (n1 := 28) (s := 7) (A := 1601) (B := 32) (C := 1184040) (lam := 129)
    piHqc128_p_blk_le piHqc128_choose_28_7 (by omega) (by decide)
  exact hmain.trans_lt hcert

/-- **Headline End-to-End `pi-HQC-128` ML Decoder Theorem (`< 2^-128`):**
For EVERY `(x, y, r1, r2, e)` with weights `≤ (67, 67, 67, 67, 134)`, EVERY transmitted
outer codeword `cw`, and EVERY deterministic ML tie-breaker `tieRank`, the exact `pi-HQC-128`
ML decoding failure probability over `pi ∼ Unif(S_26947)` is strictly below `1 / 2^128`. -/
theorem piHqc128_unconditional_mlDecoder_dfr_lt
    (x y r1 r2 e : PolyRing 26947)
    (hx : polyWeight x ≤ 67) (hy : polyWeight y ≤ 67)
    (hr1 : polyWeight r1 ≤ 67) (hr2 : polyWeight r2 ≤ 67)
    (he : polyWeight e ≤ 134)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 28 → RMBlockMsg) :
    permProb (fun pi : Equiv.Perm (Fin 26947) =>
        outerMLDecodeFail piHqc128Blocks piHqc128BlocksEquiv tieRank cw 7
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) <
      (1 : ℚ) / (2 ^ 128 : ℚ) := by
  have h129 := piHqc128_unconditional_mlDecoder_dfr_lt_129 x y r1 r2 e hx hy hr1 hr2 he tieRank cw
  exact h129.trans (by norm_num)

/-- **Complete Bundled `pi-HQC-128` Certificate (Universally Quantified Over Intra-Block Layout `eB`):**
Simultaneously certifies ring primality (`Nat.Prime 26947`), primitive-root-2
(`orderOf (2 : ZMod 26947) = 26946`), `GF(2)` cyclotomic irreducibility
(`Irreducible (Polynomial.cyclotomic 26947 (ZMod 2))`), and for EVERY intra-block layout `eB`,
BOTH the strictly stronger worst-case tie-failure event (`outerDecodeFail`) AND the actual ML
decoder failure event (`outerMLDecodeFail`) strictly below `1 / 2^129` (hence `< 1 / 2^128`). -/
theorem piHqc128_certified :
    Nat.Prime 26947 ∧
    orderOf (2 : ZMod 26947) = 26946 ∧
    Irreducible (Polynomial.cyclotomic 26947 (ZMod 2)) ∧
    (∀ (eB : (j : Fin 28) → piHqc128Blocks j ≃ Fin 5 × RM7Domain)
        (x y r1 r2 e : PolyRing 26947),
      polyWeight x ≤ 67 → polyWeight y ≤ 67 →
      polyWeight r1 ≤ 67 → polyWeight r2 ≤ 67 →
      polyWeight e ≤ 134 →
      permProb (fun pi : Equiv.Perm (Fin 26947) =>
          outerDecodeFail piHqc128Blocks (fun j => rmBlockFail 5 (eB j)) 7
            (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) <
        (1 : ℚ) / (2 ^ 129 : ℚ)) ∧
    (∀ (eB : (j : Fin 28) → piHqc128Blocks j ≃ Fin 5 × RM7Domain)
        (x y r1 r2 e : PolyRing 26947),
      polyWeight x ≤ 67 → polyWeight y ≤ 67 →
      polyWeight r1 ≤ 67 → polyWeight r2 ≤ 67 →
      polyWeight e ≤ 134 →
      ∀ (tieRank : RMBlockMsg → ℕ) (cw : Fin 28 → RMBlockMsg),
        permProb (fun pi : Equiv.Perm (Fin 26947) =>
            outerMLDecodeFail piHqc128Blocks eB tieRank cw 7
              (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) <
          (1 : ℚ) / (2 ^ 129 : ℚ)) := by
  refine ⟨prime_and_orderOf_two_26947.1,
    prime_and_orderOf_two_26947.2,
    cyclotomic_26947_irreducible_zmod2.1,
    piHqc128_unconditional_worstCase_dfr_lt_129,
    fun eB x y r1 r2 e hx hy hr1 hr2 he tieRank cw => ?_⟩
  have hmain := piHqc_unconditional_mlDecoder_dfr (n := 26947) (w := 67) (wr := 67) (we := 134)
    (n1 := 28) (delta := 6) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc128Blocks (contiguousBlocks_disjoint 26947 28 5 (by omega)) eB tieRank cw
  have hcert := cert_outer_dfr_lt (n := 26947) (W := 9112) (d := 320) (t := 160)
    (n1 := 28) (s := 7) (A := 1601) (B := 32) (C := 1184040) (lam := 129)
    piHqc128_p_blk_le piHqc128_choose_28_7 (by omega) (by decide)
  exact hmain.trans_lt hcert

end PiHqc
