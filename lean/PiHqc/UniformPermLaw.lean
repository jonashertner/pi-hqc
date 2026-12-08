module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PiHqc.UniformPermLaw: Exact Orbit-Stabilizer Pushforward of `Unif(S_n)`

Proves that for ANY `n : ℕ`, ANY fixed binary vector `v : Fin n → Bool` of Hamming weight `W`,
and ANY predicate `P : (Fin n → Bool) → Prop`, pushing `v` forward under a uniformly random
permutation `pi ∈ S_n` produces the exact uniform distribution on the weight-`W` Hamming slice:

`permProb (fun pi => P (v ∘ pi)) = weightSliceProb (boolWeight v) P`.

The proof is completely elementary via an explicit fiber equivalence
`{pi : Equiv.Perm (Fin n) // v ∘ pi = u} ≃ (supp u ≃ supp v) × (supp uᶜ ≃ supp vᶜ)`
yielding exact fiber cardinality `W! * (n - W)!`.
-/

@[expose] public section

namespace PiHqc

open scoped BigOperators

/-! ### Part 1: Boolean Vector Support, Hamming Weight, and Weight Slices -/

/-- Support of a Boolean vector `v : α → Bool`. -/
def boolSupp {α : Type*} [Fintype α] (v : α → Bool) : Finset α :=
  Finset.univ.filter (fun i => v i = true)

/-- Hamming weight of a Boolean vector `v : α → Bool`. -/
def boolWeight {α : Type*} [Fintype α] (v : α → Bool) : ℕ :=
  (boolSupp v).card

/-- Indicator Boolean vector of a subset `S : Finset α`. -/
def boolInd {α : Type*} [DecidableEq α] (S : Finset α) : α → Bool :=
  fun i => decide (i ∈ S)

lemma mem_boolSupp_iff {α : Type*} [Fintype α] (v : α → Bool) (i : α) :
    i ∈ boolSupp v ↔ v i = true := by
  simp [boolSupp]

lemma not_mem_boolSupp_iff {α : Type*} [Fintype α] (v : α → Bool) (i : α) :
    i ∉ boolSupp v ↔ v i = false := by
  simp [boolSupp]

lemma boolSupp_boolInd {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    boolSupp (boolInd S) = S := by
  ext i
  simp [boolSupp, boolInd]

lemma boolInd_boolSupp {α : Type*} [Fintype α] [DecidableEq α] (v : α → Bool) :
    boolInd (boolSupp v) = v := by
  funext i
  cases hv : v i <;> simp [boolInd, boolSupp, hv]

lemma boolWeight_le_card {α : Type*} [Fintype α] (v : α → Bool) :
    boolWeight v ≤ Fintype.card α := by
  unfold boolWeight
  calc
    (boolSupp v).card ≤ (Finset.univ : Finset α).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card α := Finset.card_univ

lemma boolWeight_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → Bool) :
    boolWeight (v ∘ e) = boolWeight v := by
  unfold boolWeight
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simpa [boolSupp] using hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simpa [boolSupp] using hj

/-- Exact weight-`W` Hamming slice `{u : α → Bool | boolWeight u = W}`. -/
def weightSlice (α : Type*) [Fintype α] [DecidableEq α] (W : ℕ) : Finset (α → Bool) :=
  Finset.univ.filter (fun u => boolWeight u = W)

lemma weightSlice_card {α : Type*} [Fintype α] [DecidableEq α] (W : ℕ) :
    (weightSlice α W).card = (Fintype.card α).choose W := by
  have hbij : (weightSlice α W).card =
      (Finset.powersetCard W (Finset.univ : Finset α)).card := by
    refine Finset.card_bij (fun u _ => boolSupp u) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      rw [← boolInd_boolSupp u₁, ← boolInd_boolSupp u₂, h]
    · intro S hS
      refine ⟨boolInd S, ?_, boolSupp_boolInd S⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [boolWeight, boolSupp_boolInd]
      exact (Finset.mem_powersetCard.mp hS).2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]

/-! ### Part 2: Exact Rational Probabilities on `S_n` and Weight Slices -/

/-- Exact uniform probability over `Equiv.Perm (Fin n)` in `ℚ`. -/
def permProb {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] : ℚ :=
  ((Finset.univ.filter P).card : ℚ) / (n.factorial : ℚ)

/-- Exact uniform probability over the weight-`W` Hamming slice `{u : α → Bool | wt u = W}` in `ℚ`. -/
def weightSliceProb {α : Type*} [Fintype α] [DecidableEq α] (W : ℕ)
    (P : (α → Bool) → Prop) [DecidablePred P] : ℚ :=
  (((weightSlice α W).filter P).card : ℚ) / ((Fintype.card α).choose W : ℚ)

lemma permProb_nonneg {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    0 ≤ permProb P := by
  unfold permProb
  positivity

lemma permProb_mono {n : ℕ} {P Q : Equiv.Perm (Fin n) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ pi, P pi → Q pi) :
    permProb P ≤ permProb Q := by
  unfold permProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter P ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Q := by
    intro pi hpi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h pi (Finset.mem_filter.mp hpi).2⟩
  exact_mod_cast Finset.card_le_card hsub

lemma permProb_congr {n : ℕ} {P Q : Equiv.Perm (Fin n) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ pi, P pi ↔ Q pi) :
    permProb P = permProb Q := by
  unfold permProb
  have hset : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter P =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Q := by
    ext pi; simp [h]
  rw [hset]

lemma weightSliceProb_nonneg {α : Type*} [Fintype α] [DecidableEq α] (W : ℕ)
    (P : (α → Bool) → Prop) [DecidablePred P] :
    0 ≤ weightSliceProb W P := by
  unfold weightSliceProb
  positivity

lemma weightSliceProb_mono {α : Type*} [Fintype α] [DecidableEq α] (W : ℕ)
    {P Q : (α → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ u, P u → Q u) :
    weightSliceProb W P ≤ weightSliceProb W Q := by
  unfold weightSliceProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (weightSlice α W).filter P ⊆ (weightSlice α W).filter Q := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huW, huP⟩
    exact Finset.mem_filter.mpr ⟨huW, h u huP⟩
  exact_mod_cast Finset.card_le_card hsub

lemma weightSliceProb_congr {α : Type*} [Fintype α] [DecidableEq α] (W : ℕ)
    {P Q : (α → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ u, P u ↔ Q u) :
    weightSliceProb W P = weightSliceProb W Q := by
  unfold weightSliceProb
  have hset : (weightSlice α W).filter P = (weightSlice α W).filter Q := by
    ext u; simp [h]
  rw [hset]

lemma weightSliceProb_true {α : Type*} [Fintype α] [DecidableEq α] {W : ℕ}
    (hW : W ≤ Fintype.card α) :
    weightSliceProb (α := α) W (fun _ => True) = 1 := by
  unfold weightSliceProb
  have hpos : (0 : ℚ) < ((Fintype.card α).choose W : ℚ) := by
    exact_mod_cast Nat.choose_pos hW
  simp only [Finset.filter_true, weightSlice_card]
  exact div_self hpos.ne'

lemma weightSliceProb_le_one {α : Type*} [Fintype α] [DecidableEq α] {W : ℕ}
    (hW : W ≤ Fintype.card α) (P : (α → Bool) → Prop) [DecidablePred P] :
    weightSliceProb W P ≤ 1 := by
  calc
    weightSliceProb W P ≤ weightSliceProb W (fun _ => True) :=
      weightSliceProb_mono W (fun _ _ => trivial)
    _ = 1 := weightSliceProb_true hW

/-- Finite union bound for `weightSliceProb`. -/
lemma weightSliceProb_exists_le_sum {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (W : ℕ) (s : Finset ι) (P : ι → (α → Bool) → Prop)
    [∀ i, DecidablePred (P i)] [DecidablePred (fun u => ∃ i ∈ s, P i u)] :
    weightSliceProb W (fun u => ∃ i ∈ s, P i u) ≤
      ∑ i ∈ s, weightSliceProb W (P i) := by
  unfold weightSliceProb
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (weightSlice α W).filter (fun u => ∃ i ∈ s, P i u) ⊆
      s.biUnion (fun i => (weightSlice α W).filter (P i)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huW, i, hi, hPi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨huW, hPi⟩⟩
  have hcard : ((weightSlice α W).filter (fun u => ∃ i ∈ s, P i u)).card ≤
      ∑ i ∈ s, ((weightSlice α W).filter (P i)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

/-! ### Part 3: Explicit Fiber Equivalence and Orbit-Stabilizer Pushforward -/

/-- Explicit bijection decomposing permutations `pi` with `v ∘ pi = u` into independent
bijections on the `1`-support and `0`-support. -/
def permFiberEquiv {n : ℕ} (v u : Fin n → Bool) :
    {pi : Equiv.Perm (Fin n) // v ∘ pi = u} ≃
      ({i : Fin n // i ∈ boolSupp u} ≃ {j : Fin n // j ∈ boolSupp v}) ×
      ({i : Fin n // i ∉ boolSupp u} ≃ {j : Fin n // j ∉ boolSupp v}) where
  toFun := fun ⟨pi, hpi⟩ =>
    ( { toFun := fun ⟨i, hi⟩ =>
          ⟨pi i, by
            rw [mem_boolSupp_iff] at hi ⊢
            have h := congrFun hpi i
            simpa [Function.comp] using h.trans hi⟩
        invFun := fun ⟨j, hj⟩ =>
          ⟨pi.symm j, by
            rw [mem_boolSupp_iff] at hj ⊢
            have h := congrFun hpi (pi.symm j)
            simp only [Function.comp, Equiv.apply_symm_apply] at h
            exact h.symm.trans hj⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (pi.symm_apply_apply i)
        right_inv := fun ⟨j, _⟩ => Subtype.ext (pi.apply_symm_apply j) },
      { toFun := fun ⟨i, hi⟩ =>
          ⟨pi i, by
            rw [not_mem_boolSupp_iff] at hi ⊢
            have h := congrFun hpi i
            simpa [Function.comp] using h.trans hi⟩
        invFun := fun ⟨j, hj⟩ =>
          ⟨pi.symm j, by
            rw [not_mem_boolSupp_iff] at hj ⊢
            have h := congrFun hpi (pi.symm j)
            simp only [Function.comp, Equiv.apply_symm_apply] at h
            exact h.symm.trans hj⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (pi.symm_apply_apply i)
        right_inv := fun ⟨j, _⟩ => Subtype.ext (pi.apply_symm_apply j) } )
  invFun := fun ⟨e₁, e₂⟩ =>
    ⟨ { toFun := fun i => if hi : i ∈ boolSupp u then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, hi⟩).1
        invFun := fun j => if hj : j ∈ boolSupp v then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, hj⟩).1
        left_inv := fun i => by
          dsimp only
          by_cases hi : i ∈ boolSupp u
          · simp [hi, (e₁ ⟨i, hi⟩).2]
          · simp [hi, (e₂ ⟨i, hi⟩).2]
        right_inv := fun j => by
          dsimp only
          by_cases hj : j ∈ boolSupp v
          · simp [hj, (e₁.symm ⟨j, hj⟩).2]
          · simp [hj, (e₂.symm ⟨j, hj⟩).2] },
      by
        funext i
        dsimp only [Function.comp, Equiv.coe_fn_mk]
        by_cases hi : i ∈ boolSupp u
        · rw [dite_eq_left hi]
          have h1 : v (e₁ ⟨i, hi⟩).1 = true := (mem_boolSupp_iff v _).mp (e₁ ⟨i, hi⟩).2
          have h2 : u i = true := (mem_boolSupp_iff u i).mp hi
          exact h1.trans h2.symm
        · rw [dite_eq_right hi]
          have h1 : v (e₂ ⟨i, hi⟩).1 = false := (not_mem_boolSupp_iff v _).mp (e₂ ⟨i, hi⟩).2
          have h2 : u i = false := (not_mem_boolSupp_iff u i).mp hi
          exact h1.trans h2.symm ⟩
  left_inv := fun ⟨pi, _⟩ => by
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ boolSupp u <;> simp
  right_inv := fun ⟨e₁, e₂⟩ => by
    apply Prod.ext
    · ext ⟨i, hi⟩
      simp
    · ext ⟨i, hi⟩
      simp [hi]

private lemma card_equiv_of_card_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (h : Fintype.card A = Fintype.card B) :
    Fintype.card (A ≃ B) = (Fintype.card A).factorial := by
  let e0 : A ≃ B := Fintype.equivOfCardEq h
  let φ : (A ≃ B) ≃ Equiv.Perm A :=
    { toFun := fun e => e.trans e0.symm
      invFun := fun p => p.trans e0
      left_inv := fun e => by ext a; simp
      right_inv := fun p => by ext a; simp }
  rw [Fintype.card_congr φ, Fintype.card_perm]

private lemma card_not_mem_boolSupp {n : ℕ} (u : Fin n → Bool) :
    Fintype.card {i : Fin n // i ∉ boolSupp u} = n - boolWeight u := by
  rw [Fintype.card_subtype]
  have hdisj : Disjoint (boolSupp u) (Finset.univ.filter (fun i => i ∉ boolSupp u)) := by
    refine Finset.disjoint_left.mpr fun i hi hni => ?_
    exact (Finset.mem_filter.mp hni).2 hi
  have hunion : boolSupp u ∪ Finset.univ.filter (fun i => i ∉ boolSupp u) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (i ∈ boolSupp u)
  have hsum : (boolSupp u).card + (Finset.univ.filter (fun i => i ∉ boolSupp u)).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  unfold boolWeight
  omega

/-- Exact fiber cardinality `|{pi ∈ S_n | v ∘ pi = u}| = W! * (n - W)!` for `wt u = wt v = W`. -/
theorem card_perm_fiber_eq {n : ℕ} (v u : Fin n → Bool) (h : boolWeight u = boolWeight v) :
    (Finset.univ.filter (fun pi : Equiv.Perm (Fin n) => v ∘ pi = u)).card =
      (boolWeight v).factorial * (n - boolWeight v).factorial := by
  have hsub : (Finset.univ.filter (fun pi : Equiv.Perm (Fin n) => v ∘ pi = u)).card =
      Fintype.card {pi : Equiv.Perm (Fin n) // v ∘ pi = u} :=
    (Fintype.card_subtype (fun pi : Equiv.Perm (Fin n) => v ∘ pi = u)).symm
  rw [hsub, Fintype.card_congr (permFiberEquiv v u), Fintype.card_prod]
  have hcard1_u : Fintype.card {i : Fin n // i ∈ boolSupp u} = boolWeight u :=
    Fintype.card_coe (boolSupp u)
  have hcard1_v : Fintype.card {j : Fin n // j ∈ boolSupp v} = boolWeight v :=
    Fintype.card_coe (boolSupp v)
  have hcard2_u : Fintype.card {i : Fin n // i ∉ boolSupp u} = n - boolWeight u :=
    card_not_mem_boolSupp u
  have hcard2_v : Fintype.card {j : Fin n // j ∉ boolSupp v} = n - boolWeight v :=
    card_not_mem_boolSupp v
  rw [card_equiv_of_card_eq (hcard1_u.trans (h.trans hcard1_v.symm)),
    card_equiv_of_card_eq (hcard2_u.trans (by rw [h, hcard2_v])),
    hcard1_u, hcard2_u, h]

/-- Exact fiberwise count of permutations satisfying `P (v ∘ pi)`. -/
theorem card_perm_filter_eq {n : ℕ} (v : Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun pi : Equiv.Perm (Fin n) => P (v ∘ pi))).card =
      ((weightSlice (Fin n) (boolWeight v)).filter P).card *
        ((boolWeight v).factorial * (n - boolWeight v).factorial) := by
  let s : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun pi => P (v ∘ pi))
  let t : Finset (Fin n → Bool) := (weightSlice (Fin n) (boolWeight v)).filter P
  have hmaps : ∀ pi ∈ s, v ∘ pi ∈ t := by
    intro pi hpi
    refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hpi).2⟩
    unfold weightSlice
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, boolWeight_comp_equiv pi v⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun pi : Equiv.Perm (Fin n) => v ∘ pi) hmaps
  rw [hfib]
  have hterm : ∀ u ∈ t,
      (s.filter (fun pi : Equiv.Perm (Fin n) => v ∘ pi = u)).card =
        (boolWeight v).factorial * (n - boolWeight v).factorial := by
    intro u hu
    have hu1 : u ∈ weightSlice (Fin n) (boolWeight v) := (Finset.mem_filter.mp hu).1
    have huW : boolWeight u = boolWeight v := (Finset.mem_filter.mp hu1).2
    have huP : P u := (Finset.mem_filter.mp hu).2
    have heq : s.filter (fun pi : Equiv.Perm (Fin n) => v ∘ pi = u) =
        Finset.univ.filter (fun pi : Equiv.Perm (Fin n) => v ∘ pi = u) := by
      ext pi
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h.symm ▸ huP, h⟩
    rw [heq]
    exact card_perm_fiber_eq v u huW
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- **Exact Orbit-Stabilizer Pushforward of `Unif(S_n)`:**
For any `n : ℕ`, any fixed `v : Fin n → Bool` of weight `W = boolWeight v`, and any predicate `P`,
the exact fraction of permutations `pi ∈ S_n` satisfying `P (v ∘ pi)` equals the exact fraction
of weight-`W` vectors `u : Fin n → Bool` satisfying `P u`. -/
theorem permProb_pushforward_eq_weightSliceProb {n : ℕ} (v : Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    permProb (fun pi : Equiv.Perm (Fin n) => P (v ∘ pi)) =
      weightSliceProb (boolWeight v) P := by
  unfold permProb weightSliceProb
  rw [Fintype.card_fin, card_perm_filter_eq v P]
  have hW : boolWeight v ≤ n := by
    simpa [Fintype.card_fin] using boolWeight_le_card v
  have hcomb : n.choose (boolWeight v) * (boolWeight v).factorial * (n - boolWeight v).factorial =
      n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hW
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos n
  have hch_pos : (0 : ℚ) < (n.choose (boolWeight v) : ℚ) := by
    exact_mod_cast Nat.choose_pos hW
  have hcomb_q : (n.factorial : ℚ) =
      (n.choose (boolWeight v) : ℚ) *
        (((boolWeight v).factorial : ℚ) * ((n - boolWeight v).factorial : ℚ)) := by
    have hq : ((n.choose (boolWeight v) * (boolWeight v).factorial *
        (n - boolWeight v).factorial : ℕ) : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast hcomb
    push_cast at hq
    linarith
  push_cast
  rw [div_eq_div_iff hfac_pos.ne' hch_pos.ne', hcomb_q]
  ring

/-- Explicit cardinality-ratio form of `permProb_pushforward_eq_weightSliceProb`. -/
theorem permProb_pushforward_eq_card_ratio {n : ℕ} (v : Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun pi : Equiv.Perm (Fin n) => P (v ∘ pi))).card : ℚ) /
        (n.factorial : ℚ) =
      ((Finset.univ.filter (fun u : Fin n → Bool => boolWeight u = boolWeight v ∧ P u)).card : ℚ) /
        (n.choose (boolWeight v) : ℚ) := by
  have h := permProb_pushforward_eq_weightSliceProb v P
  unfold permProb weightSliceProb weightSlice at h
  rw [Fintype.card_fin, Finset.filter_filter] at h
  exact h

/-- Concrete non-vacuity check on `n = 3`, weight `W = 1`: probability that coordinate `0` is `true`
equals `1/3` under both `Unif(S_3)` pushforward and the weight-`1` Hamming slice. -/
private example :
    let v : Fin 3 → Bool := fun i => decide (i.val < 1)
    permProb (fun pi : Equiv.Perm (Fin 3) => (v ∘ pi) 0 = true) =
      weightSliceProb (boolWeight v) (fun u : Fin 3 → Bool => u 0 = true) ∧
    weightSliceProb (boolWeight v) (fun u : Fin 3 → Bool => u 0 = true) = 1 / 3 := by
  dsimp only
  refine ⟨permProb_pushforward_eq_weightSliceProb
    (fun i : Fin 3 => decide (i.val < 1)) (fun u : Fin 3 → Bool => u 0 = true), ?_⟩
  let v : Fin 3 → Bool := fun i => decide (i.val < 1)
  have hvW : boolWeight v = 1 := by decide
  rw [hvW]
  unfold weightSliceProb
  have hcard : ((weightSlice (Fin 3) 1).filter (fun u : Fin 3 → Bool => u 0 = true)).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨v, ?_⟩
    ext u
    simp only [Finset.mem_filter, weightSlice, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨huW, hu0⟩
      have hsupp : boolSupp u = {0} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_boolSupp_iff u 0).mpr hu0, ?_⟩
        intro j hj
        by_contra hne
        have h2 : ({0, j} : Finset (Fin 3)) ⊆ boolSupp u := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (mem_boolSupp_iff u 0).mpr hu0
          · exact hj
        have hle : ({0, j} : Finset (Fin 3)).card ≤ (boolSupp u).card := Finset.card_le_card h2
        have hpair : ({0, j} : Finset (Fin 3)).card = 2 := Finset.card_pair (Ne.symm hne)
        unfold boolWeight at huW
        omega
      funext i
      fin_cases i
      · exact hu0
      · have h1 : (1 : Fin 3) ∉ boolSupp u := by rw [hsupp]; decide
        exact (not_mem_boolSupp_iff u 1).mp h1
      · have h2 : (2 : Fin 3) ∉ boolSupp u := by rw [hsupp]; decide
        exact (not_mem_boolSupp_iff u 2).mp h2
    · rintro rfl
      exact ⟨hvW, rfl⟩
  rw [hcard, Fintype.card_fin]
  norm_num

end PiHqc
