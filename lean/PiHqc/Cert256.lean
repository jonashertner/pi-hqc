module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PiHqc.MasterTheorem
public import PiHqc.HypergeomCert
public import PiHqc.PrattPrimality

/-!
# PiHqc.Cert256: End-to-End Unconditional Pure-Kernel Certificate for `pi-HQC-256`

Certifies the locked canonical NIST Level-5 parameter set `pi-HQC-256`:
- Ring: `F_2[X] / (X^98869 - 1)` (`n = 98869`, `98868 = 2^2 * 3 * 7 * 11 * 107`, primitive root `2`,
  irreducible `Φ_98869(X)` over `ZMod 2`).
- Code: `RS[70, 32]` (`n1 = 70, delta = 19, delta + 1 = 20`) concatenated with `RM(1, 7)^5`
  (`m = 5, n_code = 44800 <= 98869`).
- Weights: `w = 132, wr = 132, we = 264`, giving deterministic worst-case error weight
  `W_det = 2 * 132 * 132 + 264 = 35112`.
- Certified DFR: `< 2^-256` unconditionally for EVERY intra-block coordinate layout `eB`,
  EVERY secret key `(x, y)`, EVERY noise triple `(r1, r2, e)`, EVERY transmitted outer
  codeword `cw`, and EVERY deterministic ML tie-breaker `tieRank`, both for the strictly
  stronger worst-case tie-failure event (`outerDecodeFail`) and for actual ML decoding
  (`outerMLDecodeFail`).
-/

@[expose] public section

namespace PiHqc

/-- Canonical contiguous `RM(1, 7)^5` blocks for `pi-HQC-256` (`70` blocks of `640` bits). -/
def piHqc256Blocks : Fin 70 → Finset (Fin 98869) :=
  contiguousBlocks 98869 70 5 (by omega)

/-- Canonical `RM(1, 7)^5` coordinate maps for `pi-HQC-256`. -/
noncomputable def piHqc256BlocksEquiv (j : Fin 70) : piHqc256Blocks j ≃ Fin 5 × RM7Domain :=
  contiguousBlocksEquiv 98869 70 5 (by omega) j

/-- Exact pure-kernel dyadic block-failure bound for `pi-HQC-256`:
`254 * hypergeomTailProb 98869 35112 320 160 ≤ 82752 / 2^32`. -/
theorem piHqc256_p_blk_le :
    254 * hypergeomTailProb 98869 35112 320 160 ≤ (82752 : ℚ) / ((2 ^ 32 : ℕ) : ℚ) :=
  cert_p_blk_dyadic (n := 98869) (W := 35112) (d := 320) (t := 160) (A := 82752) (B := 32)
    (depth := 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Exact pure-kernel binomial value `Nat.choose 70 20 = 161884603662657876`. -/
theorem piHqc256_choose_70_20 : Nat.choose 70 20 = 161884603662657876 :=
  choose_eq_of_rangeProdAux (depth := 5) (N := 70) (K := 20) (C := 161884603662657876)
    (by omega) (by omega) (by decide)

private lemma piHqc256_outer_int_lt :
    161884603662657876 * 82752 ^ 20 < 2 ^ (32 * 20 - 256) := by
  have hsplit : 2 ^ (32 * 20 - 256) = 2 ^ 192 * 2 ^ 192 := by
    rw [← pow_add]
  rw [hsplit]
  decide

/-- **Worst-Case Tie-Failure `pi-HQC-256` Theorem (`< 2^-256`, Any Intra-Block Layout):**
For EVERY intra-block layout `eB` and EVERY `(x, y, r1, r2, e)` with weights
`≤ (132, 132, 132, 132, 264)`, the strictly stronger worst-case tie-failure probability
(`outerDecodeFail`, where every tie on every block counts as a failure) over
`pi ∼ Unif(S_98869)` is strictly below `1 / 2^256`. -/
theorem piHqc256_unconditional_worstCase_dfr_lt
    (eB : (j : Fin 70) → piHqc256Blocks j ≃ Fin 5 × RM7Domain)
    (x y r1 r2 e : PolyRing 98869)
    (hx : polyWeight x ≤ 132) (hy : polyWeight y ≤ 132)
    (hr1 : polyWeight r1 ≤ 132) (hr2 : polyWeight r2 ≤ 132)
    (he : polyWeight e ≤ 264) :
    permProb (fun pi : Equiv.Perm (Fin 98869) =>
        outerDecodeFail piHqc256Blocks (fun j => rmBlockFail 5 (eB j)) 20
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) <
      (1 : ℚ) / (2 ^ 256 : ℚ) := by
  have hmain := piHqc_unconditional_worstCase_dfr (n := 98869) (w := 132) (wr := 132) (we := 264)
    (n1 := 70) (delta := 19) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc256Blocks (contiguousBlocks_disjoint 98869 70 5 (by omega)) eB
  have hcert := cert_outer_dfr_lt (n := 98869) (W := 35112) (d := 320) (t := 160)
    (n1 := 70) (s := 20) (A := 82752) (B := 32) (C := 161884603662657876) (lam := 256)
    piHqc256_p_blk_le piHqc256_choose_70_20 (by omega) piHqc256_outer_int_lt
  exact hmain.trans_lt hcert

/-- **Headline End-to-End `pi-HQC-256` ML Decoder Theorem (`< 2^-256`):**
For EVERY `(x, y, r1, r2, e)` with weights `≤ (132, 132, 132, 132, 264)`, EVERY transmitted
outer codeword `cw`, and EVERY deterministic ML tie-breaker `tieRank`, the exact `pi-HQC-256`
ML decoding failure probability over `pi ∼ Unif(S_98869)` is strictly below `1 / 2^256`. -/
theorem piHqc256_unconditional_mlDecoder_dfr_lt
    (x y r1 r2 e : PolyRing 98869)
    (hx : polyWeight x ≤ 132) (hy : polyWeight y ≤ 132)
    (hr1 : polyWeight r1 ≤ 132) (hr2 : polyWeight r2 ≤ 132)
    (he : polyWeight e ≤ 264)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 70 → RMBlockMsg) :
    permProb (fun pi : Equiv.Perm (Fin 98869) =>
        outerMLDecodeFail piHqc256Blocks piHqc256BlocksEquiv tieRank cw 20
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) <
      (1 : ℚ) / (2 ^ 256 : ℚ) := by
  have hmain := piHqc_unconditional_mlDecoder_dfr (n := 98869) (w := 132) (wr := 132) (we := 264)
    (n1 := 70) (delta := 19) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc256Blocks (contiguousBlocks_disjoint 98869 70 5 (by omega))
    piHqc256BlocksEquiv tieRank cw
  have hcert := cert_outer_dfr_lt (n := 98869) (W := 35112) (d := 320) (t := 160)
    (n1 := 70) (s := 20) (A := 82752) (B := 32) (C := 161884603662657876) (lam := 256)
    piHqc256_p_blk_le piHqc256_choose_70_20 (by omega) piHqc256_outer_int_lt
  exact hmain.trans_lt hcert

/-- **Complete Bundled `pi-HQC-256` Certificate (Universally Quantified Over Intra-Block Layout `eB`):**
Simultaneously certifies ring primality (`Nat.Prime 98869`), primitive-root-2
(`orderOf (2 : ZMod 98869) = 98868`), `GF(2)` cyclotomic irreducibility
(`Irreducible (Polynomial.cyclotomic 98869 (ZMod 2))`), and for EVERY intra-block layout `eB`,
BOTH the strictly stronger worst-case tie-failure event (`outerDecodeFail`) AND the actual ML
decoder failure event (`outerMLDecodeFail`) strictly below `1 / 2^256`. -/
theorem piHqc256_certified :
    Nat.Prime 98869 ∧
    orderOf (2 : ZMod 98869) = 98868 ∧
    Irreducible (Polynomial.cyclotomic 98869 (ZMod 2)) ∧
    (∀ (eB : (j : Fin 70) → piHqc256Blocks j ≃ Fin 5 × RM7Domain)
        (x y r1 r2 e : PolyRing 98869),
      polyWeight x ≤ 132 → polyWeight y ≤ 132 →
      polyWeight r1 ≤ 132 → polyWeight r2 ≤ 132 →
      polyWeight e ≤ 264 →
      permProb (fun pi : Equiv.Perm (Fin 98869) =>
          outerDecodeFail piHqc256Blocks (fun j => rmBlockFail 5 (eB j)) 20
            (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) <
        (1 : ℚ) / (2 ^ 256 : ℚ)) ∧
    (∀ (eB : (j : Fin 70) → piHqc256Blocks j ≃ Fin 5 × RM7Domain)
        (x y r1 r2 e : PolyRing 98869),
      polyWeight x ≤ 132 → polyWeight y ≤ 132 →
      polyWeight r1 ≤ 132 → polyWeight r2 ≤ 132 →
      polyWeight e ≤ 264 →
      ∀ (tieRank : RMBlockMsg → ℕ) (cw : Fin 70 → RMBlockMsg),
        permProb (fun pi : Equiv.Perm (Fin 98869) =>
            outerMLDecodeFail piHqc256Blocks eB tieRank cw 20
              (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) <
          (1 : ℚ) / (2 ^ 256 : ℚ)) := by
  refine ⟨prime_and_orderOf_two_98869.1,
    prime_and_orderOf_two_98869.2,
    cyclotomic_98869_irreducible_zmod2.1,
    piHqc256_unconditional_worstCase_dfr_lt,
    fun eB x y r1 r2 e hx hy hr1 hr2 he tieRank cw => ?_⟩
  have hmain := piHqc_unconditional_mlDecoder_dfr (n := 98869) (w := 132) (wr := 132) (we := 264)
    (n1 := 70) (delta := 19) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc256Blocks (contiguousBlocks_disjoint 98869 70 5 (by omega)) eB tieRank cw
  have hcert := cert_outer_dfr_lt (n := 98869) (W := 35112) (d := 320) (t := 160)
    (n1 := 70) (s := 20) (A := 82752) (B := 32) (C := 161884603662657876) (lam := 256)
    piHqc256_p_blk_le piHqc256_choose_70_20 (by omega) piHqc256_outer_int_lt
  exact hmain.trans_lt hcert

end PiHqc
