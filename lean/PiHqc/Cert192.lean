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
# PiHqc.Cert192: End-to-End Unconditional Pure-Kernel Certificate for `pi-HQC-192`

Certifies the locked canonical NIST Level-3 parameter set `pi-HQC-192`:
- Ring: `F_2[X] / (X^59083 - 1)` (`n = 59083`, `59082 = 2 * 3 * 43 * 229`, primitive root `2`,
  irreducible `Φ_59083(X)` over `ZMod 2`).
- Code: `RS[48, 24]` (`n1 = 48, delta = 12, delta + 1 = 13`) concatenated with `RM(1, 7)^5`
  (`m = 5, n_code = 30720 <= 59083`).
- Weights: `w = 101, wr = 101, we = 202`, giving deterministic worst-case error weight
  `W_det = 2 * 101 * 101 + 202 = 20604`.
- Certified DFR: `< 2^-192` unconditionally for EVERY intra-block coordinate layout `eB`,
  EVERY secret key `(x, y)`, EVERY noise triple `(r1, r2, e)`, EVERY transmitted outer
  codeword `cw`, and EVERY deterministic ML tie-breaker `tieRank`, both for the strictly
  stronger worst-case tie-failure event (`outerDecodeFail`) and for actual ML decoding
  (`outerMLDecodeFail`).
-/

@[expose] public section

namespace PiHqc

/-- Canonical contiguous `RM(1, 7)^5` blocks for `pi-HQC-192` (`48` blocks of `640` bits). -/
def piHqc192Blocks : Fin 48 → Finset (Fin 59083) :=
  contiguousBlocks 59083 48 5 (by omega)

/-- Canonical `RM(1, 7)^5` coordinate maps for `pi-HQC-192`. -/
noncomputable def piHqc192BlocksEquiv (j : Fin 48) : piHqc192Blocks j ≃ Fin 5 × RM7Domain :=
  contiguousBlocksEquiv 59083 48 5 (by omega) j

/-- Exact pure-kernel dyadic block-failure bound for `pi-HQC-192`:
`254 * hypergeomTailProb 59083 20604 320 160 ≤ 20316 / 2^32`. -/
theorem piHqc192_p_blk_le :
    254 * hypergeomTailProb 59083 20604 320 160 ≤ (20316 : ℚ) / ((2 ^ 32 : ℕ) : ℚ) :=
  cert_p_blk_dyadic (n := 59083) (W := 20604) (d := 320) (t := 160) (A := 20316) (B := 32)
    (depth := 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Exact pure-kernel binomial value `Nat.choose 48 13 = 192928249296`. -/
theorem piHqc192_choose_48_13 : Nat.choose 48 13 = 192928249296 :=
  choose_eq_of_rangeProdAux (depth := 4) (N := 48) (K := 13) (C := 192928249296)
    (by omega) (by omega) (by decide)

/-- **Worst-Case Tie-Failure `pi-HQC-192` Theorem (`< 2^-192`, Any Intra-Block Layout):**
For EVERY intra-block layout `eB` and EVERY `(x, y, r1, r2, e)` with weights
`≤ (101, 101, 101, 101, 202)`, the strictly stronger worst-case tie-failure probability
(`outerDecodeFail`, where every tie on every block counts as a failure) over
`pi ∼ Unif(S_59083)` is strictly below `1 / 2^192`. -/
theorem piHqc192_unconditional_worstCase_dfr_lt
    (eB : (j : Fin 48) → piHqc192Blocks j ≃ Fin 5 × RM7Domain)
    (x y r1 r2 e : PolyRing 59083)
    (hx : polyWeight x ≤ 101) (hy : polyWeight y ≤ 101)
    (hr1 : polyWeight r1 ≤ 101) (hr2 : polyWeight r2 ≤ 101)
    (he : polyWeight e ≤ 202) :
    permProb (fun pi : Equiv.Perm (Fin 59083) =>
        outerDecodeFail piHqc192Blocks (fun j => rmBlockFail 5 (eB j)) 13
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) <
      (1 : ℚ) / (2 ^ 192 : ℚ) := by
  have hmain := piHqc_unconditional_worstCase_dfr (n := 59083) (w := 101) (wr := 101) (we := 202)
    (n1 := 48) (delta := 12) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc192Blocks (contiguousBlocks_disjoint 59083 48 5 (by omega)) eB
  have hcert := cert_outer_dfr_lt (n := 59083) (W := 20604) (d := 320) (t := 160)
    (n1 := 48) (s := 13) (A := 20316) (B := 32) (C := 192928249296) (lam := 192)
    piHqc192_p_blk_le piHqc192_choose_48_13 (by omega) (by decide)
  exact hmain.trans_lt hcert

/-- **Headline End-to-End `pi-HQC-192` ML Decoder Theorem (`< 2^-192`):**
For EVERY `(x, y, r1, r2, e)` with weights `≤ (101, 101, 101, 101, 202)`, EVERY transmitted
outer codeword `cw`, and EVERY deterministic ML tie-breaker `tieRank`, the exact `pi-HQC-192`
ML decoding failure probability over `pi ∼ Unif(S_59083)` is strictly below `1 / 2^192`. -/
theorem piHqc192_unconditional_mlDecoder_dfr_lt
    (x y r1 r2 e : PolyRing 59083)
    (hx : polyWeight x ≤ 101) (hy : polyWeight y ≤ 101)
    (hr1 : polyWeight r1 ≤ 101) (hr2 : polyWeight r2 ≤ 101)
    (he : polyWeight e ≤ 202)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 48 → RMBlockMsg) :
    permProb (fun pi : Equiv.Perm (Fin 59083) =>
        outerMLDecodeFail piHqc192Blocks piHqc192BlocksEquiv tieRank cw 13
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) <
      (1 : ℚ) / (2 ^ 192 : ℚ) := by
  have hmain := piHqc_unconditional_mlDecoder_dfr (n := 59083) (w := 101) (wr := 101) (we := 202)
    (n1 := 48) (delta := 12) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc192Blocks (contiguousBlocks_disjoint 59083 48 5 (by omega))
    piHqc192BlocksEquiv tieRank cw
  have hcert := cert_outer_dfr_lt (n := 59083) (W := 20604) (d := 320) (t := 160)
    (n1 := 48) (s := 13) (A := 20316) (B := 32) (C := 192928249296) (lam := 192)
    piHqc192_p_blk_le piHqc192_choose_48_13 (by omega) (by decide)
  exact hmain.trans_lt hcert

/-- **Complete Bundled `pi-HQC-192` Certificate (Universally Quantified Over Intra-Block Layout `eB`):**
Simultaneously certifies ring primality (`Nat.Prime 59083`), primitive-root-2
(`orderOf (2 : ZMod 59083) = 59082`), `GF(2)` cyclotomic irreducibility
(`Irreducible (Polynomial.cyclotomic 59083 (ZMod 2))`), and for EVERY intra-block layout `eB`,
BOTH the strictly stronger worst-case tie-failure event (`outerDecodeFail`) AND the actual ML
decoder failure event (`outerMLDecodeFail`) strictly below `1 / 2^192`. -/
theorem piHqc192_certified :
    Nat.Prime 59083 ∧
    orderOf (2 : ZMod 59083) = 59082 ∧
    Irreducible (Polynomial.cyclotomic 59083 (ZMod 2)) ∧
    (∀ (eB : (j : Fin 48) → piHqc192Blocks j ≃ Fin 5 × RM7Domain)
        (x y r1 r2 e : PolyRing 59083),
      polyWeight x ≤ 101 → polyWeight y ≤ 101 →
      polyWeight r1 ≤ 101 → polyWeight r2 ≤ 101 →
      polyWeight e ≤ 202 →
      permProb (fun pi : Equiv.Perm (Fin 59083) =>
          outerDecodeFail piHqc192Blocks (fun j => rmBlockFail 5 (eB j)) 13
            (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) <
        (1 : ℚ) / (2 ^ 192 : ℚ)) ∧
    (∀ (eB : (j : Fin 48) → piHqc192Blocks j ≃ Fin 5 × RM7Domain)
        (x y r1 r2 e : PolyRing 59083),
      polyWeight x ≤ 101 → polyWeight y ≤ 101 →
      polyWeight r1 ≤ 101 → polyWeight r2 ≤ 101 →
      polyWeight e ≤ 202 →
      ∀ (tieRank : RMBlockMsg → ℕ) (cw : Fin 48 → RMBlockMsg),
        permProb (fun pi : Equiv.Perm (Fin 59083) =>
            outerMLDecodeFail piHqc192Blocks eB tieRank cw 13
              (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) <
          (1 : ℚ) / (2 ^ 192 : ℚ)) := by
  refine ⟨prime_and_orderOf_two_59083.1,
    prime_and_orderOf_two_59083.2,
    cyclotomic_59083_irreducible_zmod2.1,
    piHqc192_unconditional_worstCase_dfr_lt,
    fun eB x y r1 r2 e hx hy hr1 hr2 he tieRank cw => ?_⟩
  have hmain := piHqc_unconditional_mlDecoder_dfr (n := 59083) (w := 101) (wr := 101) (we := 202)
    (n1 := 48) (delta := 12) (m := 5) x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨2, rfl⟩
    piHqc192Blocks (contiguousBlocks_disjoint 59083 48 5 (by omega)) eB tieRank cw
  have hcert := cert_outer_dfr_lt (n := 59083) (W := 20604) (d := 320) (t := 160)
    (n1 := 48) (s := 13) (A := 20316) (B := 32) (C := 192928249296) (lam := 192)
    piHqc192_p_blk_le piHqc192_choose_48_13 (by omega) (by decide)
  exact hmain.trans_lt hcert

end PiHqc
