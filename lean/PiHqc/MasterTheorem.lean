module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PiHqc.TriangleWeight
public import PiHqc.LinearCodeMonotone

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PiHqc.MasterTheorem: End-to-End Unconditional `pi-HQC` Master Theorem

Combines all four layers into the complete generic unconditional `pi-HQC` DFR theorem:
1. `PiHqc.TriangleWeight`: Deterministic worst-case raw-cyclic weight bound
   `wt(x * r2 + y * r1 + e) ≤ 2 * w * wr + we` (zero weak keys, zero distribution assumptions).
2. `PiHqc.UniformPermLaw`: Exact orbit-stabilizer pushforward of `Unif(S_n)` onto the exact
   Hamming weight slice `weightSlice (Fin n) W`.
3. `PiHqc.LymChebyshevNA`: LYM weight-slice monotonicity (`W ≤ W_det`) and multi-block
   Negative Upper Orthant Dependence (NUOD) across pairwise-disjoint blocks.
4. `PiHqc.LinearCodeMonotone`: Binary linear code ML monotonicity, odd-`m` Parseval all-ones
   elimination for `RM(1, 7)^m`, and exact 1-block hypergeometric union bound.

Headline theorems:
- `piHqc_unconditional_generic_dfr`: Generic outer/inner linear-code master theorem.
- `piHqc_unconditional_worstCase_dfr`: Complete `RM(1, 7)^m` unconditional worst-case DFR theorem.
- `piHqc_unconditional_mlDecoder_dfr`: Complete `RM(1, 7)^m` theorem for ANY transmitted outer
  codeword `cw` and ANY deterministic ML tie-breaker `tieRank`.
- `contiguousBlocks`: Constructive witness of `n1` pairwise-disjoint `128 * m`-bit blocks inside
  `Fin n` whenever `n1 * (128 * m) ≤ n`.
-/

@[expose] public section

namespace PiHqc

open scoped BigOperators

/-! ### Part 1: Canonical Ring-to-Boolean Bridge -/

/-- Canonical conversion of a cyclic ring element `PolyRing n = ZMod n → ZMod 2` to
a Boolean vector `Fin n → Bool`. -/
def polyToBool {n : ℕ} [NeZero n] (x : PolyRing n) : Fin n → Bool :=
  fun i => zmod2ToBool (x (i : ZMod n))

/-- `polyToBool` preserves Hamming weight identically: `boolWeight (polyToBool x) = polyWeight x`. -/
theorem boolWeight_polyToBool {n : ℕ} [NeZero n] (x : PolyRing n) :
    boolWeight (polyToBool x) = polyWeight x := by
  unfold boolWeight boolSupp polyWeight polySupp polyToBool
  refine Finset.card_bij (fun (i : Fin n) _ => (i : ZMod n)) ?_ ?_ ?_
  · intro i hi
    have hne : x (i : ZMod n) ≠ 0 := by
      simpa [zmod2ToBool] using (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by
      have h1 : ((i₁ : ZMod n)).val = i₁.val := ZMod.val_natCast_of_lt i₁.isLt
      have h2 : ((i₂ : ZMod n)).val = i₂.val := ZMod.val_natCast_of_lt i₂.isLt
      rw [← h1, ← h2, h])
  · intro z hz
    refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_, ZMod.natCast_zmod_val z⟩
    have hne : x z ≠ 0 := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [zmod2ToBool, hne]

/-! ### Part 2: Outer Decoding Failure, Monotonicity & Multi-Block NUOD Bound -/

/-- Outer decoding failure predicate: at least `t` of the `n1` inner blocks fail. -/
def outerDecodeFail {n n1 : ℕ} (B : Fin n1 → Finset (Fin n))
    (blockFail : (j : Fin n1) → (B j → Bool) → Bool) (t : ℕ) (u : Fin n → Bool) : Bool :=
  decide (t ≤ (Finset.univ.filter (fun j : Fin n1 => blockFail j (restrictBool u (B j)) = true)).card)

/-- If every inner block failure predicate is monotone increasing, then `outerDecodeFail`
is monotone increasing on `Fin n → Bool`. -/
theorem outerDecodeFail_isMonotone {n n1 : ℕ} (B : Fin n1 → Finset (Fin n))
    (blockFail : (j : Fin n1) → (B j → Bool) → Bool)
    (hmono : ∀ j : Fin n1, IsMonotoneBool (blockFail j)) (t : ℕ) :
    IsMonotoneBool (outerDecodeFail B blockFail t) := by
  intro u v huv hu
  simp only [outerDecodeFail, decide_eq_true_eq] at hu ⊢
  refine hu.trans (Finset.card_le_card fun j hj => ?_)
  have hj_u : blockFail j (restrictBool u (B j)) = true := (Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact hmono j (restrictBool u (B j)) (restrictBool v (B j)) (fun x hx => huv x.1 hx) hj_u

/-- **Multi-Block NUOD Outer Decoding Bound on Weight Slice `W`:**
For any pairwise-disjoint blocks `B : Fin n1 → Finset (Fin n)`, monotone block predicates
`blockFail j` each with 1-block failure probability at most `p ≥ 0` on `weightSlice (Fin n) W`,
the outer failure probability (at least `t` failing blocks) is at most `(n1.choose t) * p ^ t`. -/
theorem weightSliceProb_outerDecodeFail_le {n n1 t W : ℕ} (hW : W ≤ n)
    (B : Fin n1 → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (blockFail : (j : Fin n1) → (B j → Bool) → Bool)
    (hmono : ∀ j : Fin n1, IsMonotoneBool (blockFail j))
    (p : ℚ) (hp0 : 0 ≤ p)
    (hp : ∀ j : Fin n1,
      weightSliceProb W (fun u : Fin n → Bool => blockFail j (restrictBool u (B j)) = true) ≤ p) :
    weightSliceProb W (fun u : Fin n → Bool => outerDecodeFail B blockFail t u = true) ≤
      (n1.choose t : ℚ) * p ^ t := by
  let subsets : Finset (Finset (Fin n1)) :=
    Finset.powersetCard t (Finset.univ : Finset (Fin n1))
  have himp : ∀ u : Fin n → Bool,
      outerDecodeFail B blockFail t u = true →
      ∃ S ∈ subsets, ∀ j ∈ S, blockFail j (restrictBool u (B j)) = true := by
    intro u hu
    simp only [outerDecodeFail, decide_eq_true_eq] at hu
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hu
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    intro j hj
    exact (Finset.mem_filter.mp (hSsub hj)).2
  have h1 :
      weightSliceProb W (fun u : Fin n → Bool => outerDecodeFail B blockFail t u = true) ≤
      weightSliceProb W
        (fun u : Fin n → Bool =>
          ∃ S ∈ subsets, ∀ j ∈ S, blockFail j (restrictBool u (B j)) = true) :=
    weightSliceProb_mono W himp
  have h2 := weightSliceProb_exists_le_sum (α := Fin n) W subsets
    (fun S u => ∀ j ∈ S, blockFail j (restrictBool u (B j)) = true)
  have h3 :
      ∑ S ∈ subsets,
        weightSliceProb W (fun u : Fin n → Bool => ∀ j ∈ S, blockFail j (restrictBool u (B j)) = true) ≤
      ∑ _S ∈ subsets, p ^ t := by
    refine Finset.sum_le_sum fun S hS => ?_
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    have hnuod := nuod_indexed_disjoint_monotone S (by simpa [Fintype.card_fin] using hW) B
      (fun i _ j _ hij => hdisj hij) blockFail (fun j _ => hmono j)
    have hdec :
        weightSliceProb W
          (fun u : Fin n → Bool => ∀ j ∈ S, blockFail j (restrictBool u (B j)) = true) =
        @weightSliceProb (Fin n) _ _ W
          (fun u : Fin n → Bool => ∀ j ∈ S, blockFail j (restrictBool u (B j)) = true)
          (fun _ => Finset.decidableDforallFinset) :=
      @weightSliceProb_congr (Fin n) _ _ W _ _ _ (fun _ => Finset.decidableDforallFinset)
        (fun _ => Iff.rfl)
    rw [hdec]
    refine hnuod.trans ?_
    have hprod : ∀ T : Finset (Fin n1),
        0 ≤ ∏ j ∈ T, weightSliceProb W
              (fun u : Fin n → Bool => blockFail j (restrictBool u (B j)) = true) ∧
        ∏ j ∈ T, weightSliceProb W
            (fun u : Fin n → Bool => blockFail j (restrictBool u (B j)) = true) ≤
          p ^ T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact ⟨mul_nonneg (weightSliceProb_nonneg W _) ih.1,
          mul_le_mul (hp a) ih.2 ih.1 hp0⟩
    exact (hprod S).2.trans (by rw [hScard])
  have h4 : ∑ _S ∈ subsets, p ^ t = (n1.choose t : ℚ) * p ^ t := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : subsets.card = n1.choose t := by
      simp [subsets, Finset.card_powersetCard]
    rw [hcard]
  exact h1.trans (h2.trans (h3.trans h4.le))

/-! ### Part 3: Generic & `RM(1, 7)^m` Unconditional `pi-HQC` Master Theorems -/

/-- **Generic Unconditional `pi-HQC` Master Theorem:**
For ANY raw-cyclic polynomials `x, y, r1, r2, e ∈ F_2[X]/(X^n - 1)` within weight budgets
`(w, wr, we)` (no distribution or independence assumption on `(x, y, r1, r2, e)`),
ANY pairwise-disjoint blocks `B`, and ANY monotone block failure predicates `blockFail`
whose single-block failure probability at deterministic weight `W_det = 2 * w * wr + we` is
bounded by `p ≥ 0`:
`permProb (outerDecodeFail B blockFail (delta + 1) (errVec ∘ pi)) ≤ (n1.choose (delta + 1)) * p^(delta + 1)`. -/
theorem piHqc_unconditional_generic_dfr
    {n w wr we n1 delta : ℕ} [NeZero n]
    (x y r1 r2 e : PolyRing n)
    (hx : polyWeight x ≤ w) (hy : polyWeight y ≤ w)
    (hr1 : polyWeight r1 ≤ wr) (hr2 : polyWeight r2 ≤ wr)
    (he : polyWeight e ≤ we)
    (hW_det : 2 * w * wr + we ≤ n)
    (B : Fin n1 → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (blockFail : (j : Fin n1) → (B j → Bool) → Bool)
    (hmono : ∀ j : Fin n1, IsMonotoneBool (blockFail j))
    (p : ℚ) (hp0 : 0 ≤ p)
    (hp : ∀ j : Fin n1,
      weightSliceProb (2 * w * wr + we)
        (fun u : Fin n → Bool => blockFail j (restrictBool u (B j)) = true) ≤ p) :
    permProb (fun pi : Equiv.Perm (Fin n) =>
        outerDecodeFail B blockFail (delta + 1)
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) ≤
      (n1.choose (delta + 1) : ℚ) * p ^ (delta + 1) := by
  let errVec : Fin n → Bool := polyToBool (piHqcRingError x y r1 r2 e)
  have herr_wt : boolWeight errVec ≤ 2 * w * wr + we := by
    rw [boolWeight_polyToBool]
    exact piHqc_error_weight_le x y r1 r2 e hx hy hr1 hr2 he
  have hpush :
      permProb (fun pi : Equiv.Perm (Fin n) =>
        outerDecodeFail B blockFail (delta + 1) (errVec ∘ pi) = true) =
      weightSliceProb (boolWeight errVec)
        (fun u : Fin n → Bool => outerDecodeFail B blockFail (delta + 1) u = true) :=
    permProb_pushforward_eq_weightSliceProb errVec
      (fun u => outerDecodeFail B blockFail (delta + 1) u = true)
  have hlym :
      weightSliceProb (boolWeight errVec)
        (fun u : Fin n → Bool => outerDecodeFail B blockFail (delta + 1) u = true) ≤
      weightSliceProb (2 * w * wr + we)
        (fun u : Fin n → Bool => outerDecodeFail B blockFail (delta + 1) u = true) :=
    monotone_weight_slice_prob_mono_W (outerDecodeFail B blockFail (delta + 1))
      (outerDecodeFail_isMonotone B blockFail hmono (delta + 1)) herr_wt hW_det
  rw [hpush]
  exact hlym.trans (weightSliceProb_outerDecodeFail_le hW_det B hdisj blockFail hmono p hp0 hp)

/-- **HEADLINE MASTER THEOREM (`piHqc_unconditional_worstCase_dfr`):**
Unconditional, distribution-free, zero-weak-key decryption failure bound for `pi-HQC` with
inner duplicated Reed-Muller code `RM(1, 7)^m` (odd `m`) and outer threshold `delta + 1`.

For EVERY `x, y, r1, r2, e ∈ F_2[X]/(X^n - 1)` satisfying `wt x ≤ w`, `wt y ≤ w`,
`wt r1 ≤ wr`, `wt r2 ≤ wr`, `wt e ≤ we` (NO distribution assumption on `x, y, r1, r2, e`
whatsoever!) and ANY `n1` pairwise-disjoint code blocks `B_0, ..., B_{n1 - 1}` equipped
with `RM(1, 7)^m` coordinate maps `eB`:

`permProb (fun pi => outerDecodeFail B (fun j => rmBlockFail m (eB j)) (delta + 1) (errVec ∘ pi) = true)`
`≤ (n1.choose (delta + 1) : ℚ) * (min 1 (254 * hypergeomTailProb n (2 * w * wr + we) (64 * m) (32 * m))) ^ (delta + 1)`. -/
theorem piHqc_unconditional_worstCase_dfr
    {n w wr we n1 delta m : ℕ} [NeZero n]
    (x y r1 r2 e : PolyRing n)
    (hx : polyWeight x ≤ w) (hy : polyWeight y ≤ w)
    (hr1 : polyWeight r1 ≤ wr) (hr2 : polyWeight r2 ≤ wr)
    (he : polyWeight e ≤ we)
    (hW_det : 2 * w * wr + we ≤ n)
    (hm : Odd m)
    (B : Fin n1 → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (eB : (j : Fin n1) → B j ≃ Fin m × RM7Domain) :
    permProb (fun pi : Equiv.Perm (Fin n) =>
        outerDecodeFail B (fun j => rmBlockFail m (eB j)) (delta + 1)
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) ≤
      (n1.choose (delta + 1) : ℚ) *
        (min 1 (254 * hypergeomTailProb n (2 * w * wr + we) (64 * m) (32 * m))) ^ (delta + 1) := by
  have hp0 : 0 ≤ min (1 : ℚ) (254 * hypergeomTailProb n (2 * w * wr + we) (64 * m) (32 * m)) :=
    le_min (by positivity) (mul_nonneg (by positivity) (hypergeomTailProb_nonneg _ _ _ _))
  refine piHqc_unconditional_generic_dfr x y r1 r2 e hx hy hr1 hr2 he hW_det B hdisj
    (fun j => rmBlockFail m (eB j)) (fun j => rmBlockFail_isMonotone m (eB j))
    (min 1 (254 * hypergeomTailProb n (2 * w * wr + we) (64 * m) (32 * m))) hp0 ?_
  intro j
  have hblk := weightSliceProb_rmBlockFail_le (α := Fin n) hm
    (by simpa [Fintype.card_fin] using hW_det) (eB j)
  simpa [Fintype.card_fin] using hblk

/-- Actual ML outer decoding failure event on transmitted outer codeword `cw : Fin n1 → RMBlockMsg`
and arbitrary deterministic tie-breaking rank `tieRank : RMBlockMsg → ℕ`. -/
def outerMLDecodeFail {n n1 m : ℕ}
    (B : Fin n1 → Finset (Fin n))
    (eB : (j : Fin n1) → B j ≃ Fin m × RM7Domain)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg)
    (t : ℕ) (u : Fin n → Bool) : Prop :=
  t ≤ (Finset.univ.filter (fun j : Fin n1 =>
    rmMLBlockDecodeFail m tieRank (cw j)
      (boolToVec (restrictBool u (B j) ∘ (eB j).symm)))).card

instance instDecidableOuterMLDecodeFail {n n1 m : ℕ}
    (B : Fin n1 → Finset (Fin n))
    (eB : (j : Fin n1) → B j ≃ Fin m × RM7Domain)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg)
    (t : ℕ) (u : Fin n → Bool) :
    Decidable (outerMLDecodeFail B eB tieRank cw t u) :=
  Nat.decLe _ _

/-- **ACTUAL ML DECODER MASTER THEOREM (`piHqc_unconditional_mlDecoder_dfr`):**
For EVERY raw-cyclic `(x, y, r1, r2, e)` within weight budgets `(w, wr, we)`,
EVERY transmitted outer codeword `cw : Fin n1 → RMBlockMsg`, and EVERY deterministic ML
tie-breaking rank `tieRank : RMBlockMsg → ℕ`, the exact probability over `pi ∼ Unif(S_n)`
that at least `delta + 1` inner `RM(1, 7)^m` blocks fail ML decoding satisfies the same
unconditional closed-form hypergeometric bound. -/
theorem piHqc_unconditional_mlDecoder_dfr
    {n w wr we n1 delta m : ℕ} [NeZero n]
    (x y r1 r2 e : PolyRing n)
    (hx : polyWeight x ≤ w) (hy : polyWeight y ≤ w)
    (hr1 : polyWeight r1 ≤ wr) (hr2 : polyWeight r2 ≤ wr)
    (he : polyWeight e ≤ we)
    (hW_det : 2 * w * wr + we ≤ n)
    (hm : Odd m)
    (B : Fin n1 → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (eB : (j : Fin n1) → B j ≃ Fin m × RM7Domain)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg) :
    permProb (fun pi : Equiv.Perm (Fin n) =>
        outerMLDecodeFail B eB tieRank cw (delta + 1)
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) ≤
      (n1.choose (delta + 1) : ℚ) *
        (min 1 (254 * hypergeomTailProb n (2 * w * wr + we) (64 * m) (32 * m))) ^ (delta + 1) := by
  have hm_pos : 0 < m := by
    rcases hm with ⟨k, rfl⟩
    omega
  have hle :
      permProb (fun pi : Equiv.Perm (Fin n) =>
        outerMLDecodeFail B eB tieRank cw (delta + 1)
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) ≤
      permProb (fun pi : Equiv.Perm (Fin n) =>
        outerDecodeFail B (fun j => rmBlockFail m (eB j)) (delta + 1)
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi) = true) := by
    refine permProb_mono fun pi hpi => ?_
    simp only [outerDecodeFail, decide_eq_true_eq]
    refine hpi.trans (Finset.card_le_card fun j hj => ?_)
    have hfail := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hlin := rmMLBlockDecodeFail_implies_linearCodeMLFail hm_pos tieRank (cw j) _ hfail
    rwa [vecToBool_boolToVec] at hlin
  exact hle.trans (piHqc_unconditional_worstCase_dfr x y r1 r2 e hx hy hr1 hr2 he hW_det hm B hdisj eB)

/-! ### Part 4: Canonical Contiguous HQC Block Partition Witness -/

/-- Embedding of block `j`'s local index `Fin (128 * m)` into contiguous slice
`[j * 128 * m, (j + 1) * 128 * m)` of `Fin n`. -/
def contiguousBlockEmbed (n n1 m : ℕ) (h : n1 * (128 * m) ≤ n) (j : Fin n1) :
    Fin (128 * m) ↪ Fin n where
  toFun := fun k =>
    ⟨j.val * (128 * m) + k.val, by
      have hj1 : j.val + 1 ≤ n1 := j.isLt
      have hmul : (j.val + 1) * (128 * m) ≤ n1 * (128 * m) :=
        Nat.mul_le_mul_right (128 * m) hj1
      have hlt : j.val * (128 * m) + k.val < (j.val + 1) * (128 * m) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left k.isLt _
      omega⟩
  inj' := fun k₁ k₂ hk => by
    have hv : j.val * (128 * m) + k₁.val = j.val * (128 * m) + k₂.val :=
      congrArg Fin.val hk
    exact Fin.ext (by omega)

/-- Standard contiguous `128 * m`-bit blocks inside `Fin n` whenever `n1 * (128 * m) ≤ n`. -/
def contiguousBlocks (n n1 m : ℕ) (h : n1 * (128 * m) ≤ n) (j : Fin n1) : Finset (Fin n) :=
  Finset.univ.map (contiguousBlockEmbed n n1 m h j)

/-- The canonical contiguous blocks are pairwise disjoint. -/
theorem contiguousBlocks_disjoint (n n1 m : ℕ) (h : n1 * (128 * m) ≤ n) :
    Pairwise (fun i j => Disjoint (contiguousBlocks n n1 m h i) (contiguousBlocks n n1 m h j)) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
  rcases Finset.mem_map.mp hxi with ⟨k₁, _, rfl⟩
  rcases Finset.mem_map.mp hxj with ⟨k₂, _, heq⟩
  have hval : i.val * (128 * m) + k₁.val = j.val * (128 * m) + k₂.val :=
    congrArg Fin.val heq.symm
  have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (i.val + 1) * (128 * m) ≤ j.val * (128 * m) :=
      Nat.mul_le_mul_right (128 * m) hlt
    have h2 : i.val * (128 * m) + k₁.val < (i.val + 1) * (128 * m) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k₁.isLt _
    omega
  · have h1 : (j.val + 1) * (128 * m) ≤ i.val * (128 * m) :=
      Nat.mul_le_mul_right (128 * m) hgt
    have h2 : j.val * (128 * m) + k₂.val < (j.val + 1) * (128 * m) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left k₂.isLt _
    omega

/-- Coordinate equivalence `contiguousBlocks n n1 m h j ≃ Fin m × RM7Domain`. -/
noncomputable def contiguousBlocksEquiv (n n1 m : ℕ) (h : n1 * (128 * m) ≤ n) (j : Fin n1) :
    contiguousBlocks n n1 m h j ≃ Fin m × RM7Domain := by
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_coe, contiguousBlocks, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, card_rm7Domain, Nat.mul_comm]

/-- Non-vacuity check: instantiates `piHqc_unconditional_mlDecoder_dfr` on exact NIST HQC-128
dimensions (`n = 17669, w = 66, wr = 75, we = 75, n1 = 46, delta = 15, m = 3`) with the
canonical contiguous `RM(1, 7)^3` block partition and zero distribution assumptions. -/
private example (x y r1 r2 e : PolyRing 17669)
    (hx : polyWeight x ≤ 66) (hy : polyWeight y ≤ 66)
    (hr1 : polyWeight r1 ≤ 75) (hr2 : polyWeight r2 ≤ 75)
    (he : polyWeight e ≤ 75)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg) :
    permProb (fun pi : Equiv.Perm (Fin 17669) =>
        outerMLDecodeFail
          (contiguousBlocks 17669 46 3 (by omega))
          (contiguousBlocksEquiv 17669 46 3 (by omega))
          tieRank cw 16
          (polyToBool (piHqcRingError x y r1 r2 e) ∘ pi)) ≤
      (Nat.choose 46 16 : ℚ) *
        (min 1 (254 * hypergeomTailProb 17669 (2 * 66 * 75 + 75) (64 * 3) (32 * 3))) ^ 16 :=
  piHqc_unconditional_mlDecoder_dfr x y r1 r2 e hx hy hr1 hr2 he (by omega) ⟨1, rfl⟩
    (contiguousBlocks 17669 46 3 (by omega))
    (contiguousBlocks_disjoint 17669 46 3 (by omega))
    (contiguousBlocksEquiv 17669 46 3 (by omega))
    tieRank cw

end PiHqc
