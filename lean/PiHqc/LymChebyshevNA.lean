module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PiHqc.UniformPermLaw
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PiHqc.LymChebyshevNA: Elementary Pure-Combinatorics Negative Upper Orthant Dependence

Proves Negative Upper Orthant Dependence (NUOD) on exact Hamming weight slices `{u | wt u = W}`
from scratch using 100% elementary combinatorics (no Borcea-Branden-Liggett theory, no real
analysis, no floating point):

1. **Theorem 1 (`lym_monotone_layer_prob_mono`):** LYM double-counting monotonicity of
   layer probabilities `layerProb f u ≤ layerProb f (u + 1)` for any monotone Boolean function `f`.
2. **Theorem 2 (`chebyshev_sum_anti_mono_on`, `chebyshev_sum_anti_mono`):** Discrete Chebyshev
   sum inequality for monotone vs. antitone functions under any finite probability weights.
3. **Theorem 3 (`nuod_two_disjoint_monotone`):** Negative correlation of any two monotone
   events supported on complementary subsets `B ⊔ R = univ` on any weight slice `W ≤ n`.
4. **Theorem 4 (`nuod_indexed_disjoint_monotone`, `nuod_finset_disjoint_monotone`):**
   Multi-block NUOD by induction on `k` for any family of pairwise-disjoint blocks `B_j`
   and monotone block predicates `f_j`.
5. **Theorem 5 (`monotone_layerProb_mono`, `monotone_weight_slice_prob_mono_W`):**
   Weight-slice monotonicity `W1 ≤ W2 ≤ n → weightSliceProb W1 P ≤ weightSliceProb W2 P`
   for any monotone predicate `P`.
-/

@[expose] public section

namespace PiHqc

open scoped BigOperators

/-! ### Part 1: Monotone Boolean Functions & LYM Layer Monotonicity -/

/-- A Boolean predicate `f : (α → Bool) → Bool` is monotone increasing if flipping coordinates
from `false` to `true` preserves `f u = true`. -/
def IsMonotoneBool {α : Type*} [Fintype α] (f : (α → Bool) → Bool) : Prop :=
  ∀ u v : α → Bool, (∀ i, u i = true → v i = true) → f u = true → f v = true

/-- Restriction of a Boolean vector `u : α → Bool` to a subset `B : Finset α`. -/
abbrev restrictBool {α : Type*} (u : α → Bool) (B : Finset α) : B → Bool :=
  u ∘ Subtype.val

/-- Exact fraction of weight-`u` vectors on `α` where `f v = true`. -/
def layerProb {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → Bool) (u : ℕ) : ℚ :=
  weightSliceProb u (fun v => f v = true)

private lemma card_false_eq {α : Type*} [Fintype α] [DecidableEq α] (v : α → Bool) :
    (Finset.univ.filter (fun i : α => v i = false)).card = Fintype.card α - boolWeight v := by
  have hdisj : Disjoint (boolSupp v) (Finset.univ.filter (fun i : α => v i = false)) := by
    refine Finset.disjoint_left.mpr fun i hi hni => ?_
    have h1 : v i = true := (mem_boolSupp_iff v i).mp hi
    have h2 : v i = false := (Finset.mem_filter.mp hni).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : boolSupp v ∪ Finset.univ.filter (fun i : α => v i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_boolSupp_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases v i <;> simp
  have hsum : (boolSupp v).card + (Finset.univ.filter (fun i : α => v i = false)).card =
      Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  unfold boolWeight
  omega

private lemma boolSupp_update_true {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → Bool) (i : α) :
    boolSupp (Function.update v i true) = insert i (boolSupp v) := by
  ext j
  simp only [mem_boolSupp_iff, Finset.mem_insert]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma boolWeight_update_true_of_false {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → Bool) {i : α} (hi : v i = false) :
    boolWeight (Function.update v i true) = boolWeight v + 1 := by
  unfold boolWeight
  rw [boolSupp_update_true, Finset.card_insert_of_notMem]
  exact (not_mem_boolSupp_iff v i).mpr hi

/-- **Theorem 1 (LYM Double-Counting Monotonicity):**
For any finite type `α`, any monotone `f : (α → Bool) → Bool`, and any `u + 1 ≤ |α|`,
`layerProb f u ≤ layerProb f (u + 1)`. -/
theorem lym_monotone_layer_prob_mono {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) (hf : IsMonotoneBool f)
    {u : ℕ} (hu : u + 1 ≤ Fintype.card α) :
    layerProb f u ≤ layerProb f (u + 1) := by
  set m : ℕ := Fintype.card α
  set A₁ : Finset (α → Bool) := (weightSlice α u).filter (fun v => f v = true)
  set A₂ : Finset (α → Bool) := (weightSlice α (u + 1)).filter (fun w => f w = true)
  let E₁ : Finset ((α → Bool) × α) := (A₁ ×ˢ Finset.univ).filter (fun p => p.1 p.2 = false)
  let E₂ : Finset ((α → Bool) × α) := (A₂ ×ˢ Finset.univ).filter (fun p => p.1 p.2 = true)
  have hE₁ : E₁.card = A₁.card * (m - u) := by
    have hmaps : ∀ p ∈ E₁, p.1 ∈ A₁ := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hterm : ∀ v ∈ A₁, (E₁.filter (fun p => p.1 = v)).card = m - u := by
      intro v hv
      have hvW : boolWeight v = u := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hbij : (E₁.filter (fun p => p.1 = v)).card =
          (Finset.univ.filter (fun i : α => v i = false)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpE, hp1⟩
          have hpF : p.1 p.2 = false := (Finset.mem_filter.mp hpE).2
          rw [hp1] at hpF
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpF⟩
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : p₁.1 = v := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 = v := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (h1.trans h2.symm) h
        · intro i hi
          refine ⟨(v, i), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩,
            (Finset.mem_filter.mp hi).2⟩
      rw [hbij, card_false_eq v, hvW]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hE₂ : E₂.card = A₂.card * (u + 1) := by
    have hmaps : ∀ p ∈ E₂, p.1 ∈ A₂ := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hterm : ∀ w ∈ A₂, (E₂.filter (fun p => p.1 = w)).card = u + 1 := by
      intro w hw
      have hwW : boolWeight w = u + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hbij : (E₂.filter (fun p => p.1 = w)).card = (boolSupp w).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpE, hp1⟩
          have hpT : p.1 p.2 = true := (Finset.mem_filter.mp hpE).2
          rw [hp1] at hpT
          exact (mem_boolSupp_iff w p.2).mpr hpT
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : p₁.1 = w := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 = w := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (h1.trans h2.symm) h
        · intro i hi
          refine ⟨(w, i), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩,
            (mem_boolSupp_iff w i).mp hi⟩
      rw [hbij]
      exact hwW
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hle_E : E₁.card ≤ E₂.card := by
    refine Finset.card_le_card_of_injOn (fun p => (Function.update p.1 p.2 true, p.2)) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpProd, hpFalse⟩
      have hvA₁ : p.1 ∈ A₁ := (Finset.mem_product.mp hpProd).1
      rcases Finset.mem_filter.mp hvA₁ with ⟨hvSlice, hfv⟩
      have hvW : boolWeight p.1 = u := (Finset.mem_filter.mp hvSlice).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [boolWeight_update_true_of_false p.1 hpFalse, hvW]
        · refine hf p.1 (Function.update p.1 p.2 true) ?_ hfv
          intro j hj
          by_cases hjp : j = p.2
          · subst hjp; simp
          · simp [Function.update_of_ne hjp, hj]
      · simp
    · intro p₁ hp₁ p₂ hp₂ h
      dsimp only at h
      rcases Prod.mk.inj h with ⟨hfun, hi⟩
      have hf₁ : p₁.1 p₁.2 = false := (Finset.mem_filter.mp hp₁).2
      have hf₂ : p₂.1 p₂.2 = false := (Finset.mem_filter.mp hp₂).2
      refine Prod.ext ?_ hi
      funext j
      by_cases hj : j = p₁.2
      · subst hj
        rw [hf₁, hi, hf₂]
      · have hj₂ : j ≠ p₂.2 := by rwa [← hi]
        have hval := congrFun hfun j
        rwa [Function.update_of_ne hj, Function.update_of_ne hj₂] at hval
  have hcount : A₁.card * (m - u) ≤ A₂.card * (u + 1) := by
    rwa [hE₁, hE₂] at hle_E
  have habs : m.choose (u + 1) * (u + 1) = m.choose u * (m - u) :=
    Nat.choose_succ_right_eq m u
  have hcross_mul : (A₁.card * m.choose (u + 1)) * (u + 1) ≤ (A₂.card * m.choose u) * (u + 1) := by
    calc
      (A₁.card * m.choose (u + 1)) * (u + 1)
          = A₁.card * (m.choose (u + 1) * (u + 1)) := by ring
      _ = A₁.card * (m.choose u * (m - u)) := by rw [habs]
      _ = (A₁.card * (m - u)) * m.choose u := by ring
      _ ≤ (A₂.card * (u + 1)) * m.choose u := Nat.mul_le_mul_right _ hcount
      _ = (A₂.card * m.choose u) * (u + 1) := by ring
  have hcross : A₁.card * m.choose (u + 1) ≤ A₂.card * m.choose u :=
    Nat.le_of_mul_le_mul_right hcross_mul (Nat.succ_pos u)
  have hc1_pos : (0 : ℚ) < (m.choose u : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : u ≤ m)
  have hc2_pos : (0 : ℚ) < (m.choose (u + 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos hu
  unfold layerProb weightSliceProb
  rw [div_le_div_iff₀ hc1_pos hc2_pos]
  exact_mod_cast hcross

/-- **Theorem 5 (General Weight-Slice Monotonicity):**
For any monotone `f : (α → Bool) → Bool` and `W1 ≤ W2 ≤ |α|`,
`layerProb f W1 ≤ layerProb f W2`. -/
theorem monotone_layerProb_mono {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) (hf : IsMonotoneBool f)
    {W1 W2 : ℕ} (h12 : W1 ≤ W2) (h2 : W2 ≤ Fintype.card α) :
    layerProb f W1 ≤ layerProb f W2 := by
  induction h12 with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact (ih (by omega)).trans (lym_monotone_layer_prob_mono f hf h2)

/-- **Theorem 5 (`Fin n` Specialization):**
For any monotone `P : (Fin n → Bool) → Bool` and `W1 ≤ W2 ≤ n`,
`weightSliceProb W1 (fun u => P u = true) ≤ weightSliceProb W2 (fun u => P u = true)`. -/
theorem monotone_weight_slice_prob_mono_W {n : ℕ}
    (P : (Fin n → Bool) → Bool) (hP : IsMonotoneBool P)
    {W1 W2 : ℕ} (h12 : W1 ≤ W2) (h2 : W2 ≤ n) :
    weightSliceProb W1 (fun u => P u = true) ≤ weightSliceProb W2 (fun u => P u = true) :=
  monotone_layerProb_mono P hP h12 (by simpa [Fintype.card_fin] using h2)

/-! ### Part 2: Discrete Chebyshev Anti-Monotone Sum Inequality -/

/-- **Theorem 2 (Subset Version: Chebyshev Anti-Monotone Inequality):**
For any finite probability distribution `p` on a subset `s` of a linearly ordered index type `ι`,
and functions `a` monotone on `s` and `b` antitone on `s`,
`∑ i ∈ s, p i * (a i * b i) ≤ (∑ i ∈ s, p i * a i) * (∑ i ∈ s, p i * b i)`. -/
theorem chebyshev_sum_anti_mono_on {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (p a b : ι → ℚ)
    (hp_nonneg : ∀ i ∈ s, 0 ≤ p i)
    (hp_sum : ∑ i ∈ s, p i = 1)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → a i ≤ a j)
    (hb : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → b j ≤ b i) :
    ∑ i ∈ s, p i * (a i * b i) ≤ (∑ i ∈ s, p i * a i) * (∑ i ∈ s, p i * b i) := by
  have hD_nonpos : ∑ i ∈ s, ∑ j ∈ s, p i * p j * ((a i - a j) * (b i - b j)) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    have hpij : 0 ≤ p i * p j := mul_nonneg (hp_nonneg i hi) (hp_nonneg j hj)
    have hprod : (a i - a j) * (b i - b j) ≤ 0 := by
      rcases le_total i j with hij | hji
      · have h1 : a i - a j ≤ 0 := sub_nonpos.mpr (ha i hi j hj hij)
        have h2 : 0 ≤ b i - b j := sub_nonneg.mpr (hb i hi j hj hij)
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
      · have h1 : 0 ≤ a i - a j := sub_nonneg.mpr (ha j hj i hi hji)
        have h2 : b i - b j ≤ 0 := sub_nonpos.mpr (hb j hj i hi hji)
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    exact mul_nonpos_of_nonneg_of_nonpos hpij hprod
  have hD_expand :
      ∑ i ∈ s, ∑ j ∈ s, p i * p j * ((a i - a j) * (b i - b j)) =
        2 * (∑ i ∈ s, p i * (a i * b i)) -
          2 * ((∑ i ∈ s, p i * a i) * (∑ i ∈ s, p i * b i)) := by
    have hterm : ∀ i ∈ s, ∀ j ∈ s,
        p i * p j * ((a i - a j) * (b i - b j)) =
          ((p i * (a i * b i)) * p j + p i * (p j * (a j * b j))) -
            ((p i * a i) * (p j * b j) + (p i * b i) * (p j * a j)) := by
      intro i _ j _; ring
    calc
      ∑ i ∈ s, ∑ j ∈ s, p i * p j * ((a i - a j) * (b i - b j))
          = ∑ i ∈ s, ∑ j ∈ s,
              (((p i * (a i * b i)) * p j + p i * (p j * (a j * b j))) -
                ((p i * a i) * (p j * b j) + (p i * b i) * (p j * a j))) := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
      _ = ((∑ i ∈ s, ∑ j ∈ s, (p i * (a i * b i)) * p j) +
            (∑ i ∈ s, ∑ j ∈ s, p i * (p j * (a j * b j)))) -
          ((∑ i ∈ s, ∑ j ∈ s, (p i * a i) * (p j * b j)) +
            (∑ i ∈ s, ∑ j ∈ s, (p i * b i) * (p j * a j))) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = ((∑ i ∈ s, (p i * (a i * b i)) * (∑ j ∈ s, p j)) +
            ((∑ i ∈ s, p i) * (∑ j ∈ s, p j * (a j * b j)))) -
          (((∑ i ∈ s, p i * a i) * (∑ j ∈ s, p j * b j)) +
            ((∑ i ∈ s, p i * b i) * (∑ j ∈ s, p j * a j))) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * (∑ i ∈ s, p i * (a i * b i)) -
            2 * ((∑ i ∈ s, p i * a i) * (∑ i ∈ s, p i * b i)) := by
            rw [hp_sum]
            simp only [mul_one, one_mul]
            ring
  linarith

/-- **Theorem 2 (Global Version: Chebyshev Anti-Monotone Inequality):**
For any finite linearly ordered type `ι`, probability weights `p : ι → ℚ` (`p i ≥ 0`, `∑ p i = 1`),
monotone `a : ι → ℚ`, and antitone `b : ι → ℚ`:
`∑ i, p i * (a i * b i) ≤ (∑ i, p i * a i) * (∑ i, p i * b i)`. -/
theorem chebyshev_sum_anti_mono {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p a b : ι → ℚ)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1)
    (ha : Monotone a)
    (hb : Antitone b) :
    ∑ i, p i * (a i * b i) ≤ (∑ i, p i * a i) * (∑ i, p i * b i) :=
  chebyshev_sum_anti_mono_on Finset.univ p a b
    (fun i _ => hp_nonneg i) hp_sum
    (fun _ _ _ _ h => ha h) (fun _ _ _ _ h => hb h)

/-! ### Part 3: Partition Splitting of Weight Slices & Two-Block NUOD -/

/-- Equivalence splitting `α → Bool` across a complementary partition `B ⊔ R = univ`. -/
def splitBoolEquiv {α : Type*} [Fintype α] [DecidableEq α]
    {B R : Finset α} (hdisj : Disjoint B R) (hcover : B ∪ R = Finset.univ) :
    (α → Bool) ≃ (B → Bool) × (R → Bool) where
  toFun := fun u => (restrictBool u B, restrictBool u R)
  invFun := fun p i =>
    if hi : i ∈ B then p.1 ⟨i, hi⟩
    else p.2 ⟨i, by
      have hmem : i ∈ B ∪ R := hcover ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hmem).resolve_left hi⟩
  left_inv := fun u => by
    funext i
    by_cases hi : i ∈ B <;> simp [restrictBool, hi]
  right_inv := fun ⟨v, w⟩ => by
    apply Prod.ext
    · funext ⟨i, hi⟩
      simp [restrictBool, hi]
    · funext ⟨i, hi⟩
      have hni : i ∉ B := Finset.disjoint_right.mp hdisj hi
      simp [restrictBool, hni]

lemma boolWeight_split {α : Type*} [Fintype α] [DecidableEq α]
    {B R : Finset α} (hdisj : Disjoint B R) (hcover : B ∪ R = Finset.univ) (u : α → Bool) :
    boolWeight u = boolWeight (restrictBool u B) + boolWeight (restrictBool u R) := by
  have hB : boolWeight (restrictBool u B) = (boolSupp u ∩ B).card := by
    unfold boolWeight
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_inter.mpr ⟨(mem_boolSupp_iff u x.1).mpr ((mem_boolSupp_iff _ x).mp hx), x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiu, hiB⟩
      exact ⟨⟨i, hiB⟩, (mem_boolSupp_iff _ _).mpr ((mem_boolSupp_iff u i).mp hiu), rfl⟩
  have hR : boolWeight (restrictBool u R) = (boolSupp u ∩ R).card := by
    unfold boolWeight
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_inter.mpr ⟨(mem_boolSupp_iff u x.1).mpr ((mem_boolSupp_iff _ x).mp hx), x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiu, hiR⟩
      exact ⟨⟨i, hiR⟩, (mem_boolSupp_iff _ _).mpr ((mem_boolSupp_iff u i).mp hiu), rfl⟩
  have hdisj' : Disjoint (boolSupp u ∩ B) (boolSupp u ∩ R) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion' : (boolSupp u ∩ B) ∪ (boolSupp u ∩ R) = boolSupp u := by
    rw [← Finset.inter_union_distrib_left, hcover, Finset.inter_univ]
  rw [hB, hR, ← Finset.card_union_of_disjoint hdisj', hunion']
  rfl

/-- Exact hypergeometric-stratified cardinality decomposition of a product event on a
weight slice `weightSlice α W` across a complementary partition `B ⊔ R = univ`. -/
theorem splitWeightSlice_card_filtered {α : Type*} [Fintype α] [DecidableEq α]
    {B R : Finset α} (hdisj : Disjoint B R) (hcover : B ∪ R = Finset.univ)
    (W : ℕ) (P : (B → Bool) → Prop) (Q : (R → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((weightSlice α W).filter (fun u => P (restrictBool u B) ∧ Q (restrictBool u R))).card =
      ∑ k ∈ (Finset.range (W + 1)).filter (fun k => k ≤ B.card ∧ W - k ≤ R.card),
        ((weightSlice B k).filter P).card * ((weightSlice R (W - k)).filter Q).card := by
  let S : Finset ℕ := (Finset.range (W + 1)).filter (fun k => k ≤ B.card ∧ W - k ≤ R.card)
  let A : Finset (α → Bool) :=
    (weightSlice α W).filter (fun u => P (restrictBool u B) ∧ Q (restrictBool u R))
  have hmaps : ∀ u ∈ A, boolWeight (restrictBool u B) ∈ S := by
    intro u hu
    have huW : boolWeight u = W := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hsp := boolWeight_split hdisj hcover u
    have hB_le : boolWeight (restrictBool u B) ≤ B.card := by
      simpa [Fintype.card_coe] using boolWeight_le_card (restrictBool u B)
    have hR_le : boolWeight (restrictBool u R) ≤ R.card := by
      simpa [Fintype.card_coe] using boolWeight_le_card (restrictBool u R)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hB_le, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hbij : (A.filter (fun u => boolWeight (restrictBool u B) = k)).card =
      (((weightSlice B k).filter P) ×ˢ ((weightSlice R (W - k)).filter Q)).card := by
    refine Finset.card_bij (fun u _ => splitBoolEquiv hdisj hcover u) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA, huBk⟩
      rcases Finset.mem_filter.mp huA with ⟨huSlice, huP, huQ⟩
      have huW : boolWeight u = W := (Finset.mem_filter.mp huSlice).2
      have hsp := boolWeight_split hdisj hcover u
      have huRk : boolWeight (restrictBool u R) = W - k := by omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huBk⟩, huP⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huRk⟩, huQ⟩⟩
    · intro u₁ _ u₂ _ h
      exact (splitBoolEquiv hdisj hcover).injective h
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hp1W, hp1P⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hp2W, hp2Q⟩
      have hw1 : boolWeight p.1 = k := (Finset.mem_filter.mp hp1W).2
      have hw2 : boolWeight p.2 = W - k := (Finset.mem_filter.mp hp2W).2
      let u := (splitBoolEquiv hdisj hcover).symm p
      have hu_eq : splitBoolEquiv hdisj hcover u = p :=
        (splitBoolEquiv hdisj hcover).apply_symm_apply p
      have huB : restrictBool u B = p.1 := congrArg Prod.fst hu_eq
      have huR : restrictBool u R = p.2 := congrArg Prod.snd hu_eq
      refine ⟨u, ?_, hu_eq⟩
      refine Finset.mem_filter.mpr ⟨?_, by rw [huB, hw1]⟩
      refine Finset.mem_filter.mpr ⟨?_, by rwa [huB], by rwa [huR]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [boolWeight_split hdisj hcover u, huB, huR, hw1, hw2]
      omega
  rw [hbij, Finset.card_product]

/-- Unfiltered `Finset.range (W + 1)` form of `splitWeightSlice_card_filtered` (zero terms
for `k > B.card` or `W - k > R.card`). -/
theorem splitWeightSlice_card {α : Type*} [Fintype α] [DecidableEq α]
    {B R : Finset α} (hdisj : Disjoint B R) (hcover : B ∪ R = Finset.univ)
    (W : ℕ) (P : (B → Bool) → Prop) (Q : (R → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((weightSlice α W).filter (fun u => P (restrictBool u B) ∧ Q (restrictBool u R))).card =
      ∑ k ∈ Finset.range (W + 1),
        ((weightSlice B k).filter P).card * ((weightSlice R (W - k)).filter Q).card := by
  rw [splitWeightSlice_card_filtered hdisj hcover W P Q]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
  have hcond : ¬ (k ≤ B.card ∧ W - k ≤ R.card) := fun hc =>
    hnot (Finset.mem_filter.mpr ⟨hk, hc⟩)
  by_cases hB : k ≤ B.card
  · have hR : R.card < W - k := by omega
    have hemp : (weightSlice R (W - k)).filter Q = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
      have hwW : boolWeight w = W - k := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hwle : boolWeight w ≤ R.card := by
        simpa [Fintype.card_coe] using boolWeight_le_card w
      omega
    simp [hemp]
  · have hBgt : B.card < k := by omega
    have hemp : (weightSlice B k).filter P = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
      have hvW : boolWeight v = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hvle : boolWeight v ≤ B.card := by
        simpa [Fintype.card_coe] using boolWeight_le_card v
      omega
    simp [hemp]

/-- Exact hypergeometric mixture identity for `weightSliceProb` of a product event across `B ⊔ R`. -/
private lemma weightSliceProb_split_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {B R : Finset α} (hdisj : Disjoint B R) (hcover : B ∪ R = Finset.univ)
    (W : ℕ) (P : (B → Bool) → Prop) (Q : (R → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    weightSliceProb W (fun u => P (restrictBool u B) ∧ Q (restrictBool u R)) =
      ∑ k ∈ (Finset.range (W + 1)).filter (fun k => k ≤ B.card ∧ W - k ≤ R.card),
        (((B.card.choose k : ℚ) * (R.card.choose (W - k) : ℚ)) /
            ((Fintype.card α).choose W : ℚ)) *
          (weightSliceProb k P * weightSliceProb (W - k) Q) := by
  unfold weightSliceProb
  rw [splitWeightSlice_card_filtered hdisj hcover W P Q]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases (Finset.mem_filter.mp hk).2 with ⟨hkB, hkR⟩
  have hBpos : (0 : ℚ) < (B.card.choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos hkB
  have hRpos : (0 : ℚ) < (R.card.choose (W - k) : ℚ) := by
    exact_mod_cast Nat.choose_pos hkR
  rw [Fintype.card_coe, Fintype.card_coe]
  field_simp [hBpos.ne', hRpos.ne']

/-- **Theorem 3 (Two-Block NUOD, `∧` Form):**
For any partition `B ⊔ R = univ`, any `W ≤ |α|`, and any monotone `f : (B → Bool) → Bool`
and `g : (R → Bool) → Bool`,
`P_W(f(u|_B) ∧ g(u|_R)) ≤ P_W(f(u|_B)) * P_W(g(u|_R))`. -/
theorem nuod_two_disjoint_monotone_and {α : Type*} [Fintype α] [DecidableEq α]
    {B R : Finset α} (hdisj : Disjoint B R) (hcover : B ∪ R = Finset.univ)
    {W : ℕ} (hW : W ≤ Fintype.card α)
    (f : (B → Bool) → Bool) (hf : IsMonotoneBool f)
    (g : (R → Bool) → Bool) (hg : IsMonotoneBool g) :
    weightSliceProb W (fun u => f (restrictBool u B) = true ∧ g (restrictBool u R) = true) ≤
      weightSliceProb W (fun u => f (restrictBool u B) = true) *
        weightSliceProb W (fun u => g (restrictBool u R) = true) := by
  let S : Finset ℕ := (Finset.range (W + 1)).filter (fun k => k ≤ B.card ∧ W - k ≤ R.card)
  let p : ℕ → ℚ := fun k =>
    ((B.card.choose k : ℚ) * (R.card.choose (W - k) : ℚ)) / ((Fintype.card α).choose W : ℚ)
  let a : ℕ → ℚ := fun k => layerProb f k
  let b : ℕ → ℚ := fun k => layerProb g (W - k)
  have hfg : weightSliceProb W (fun u => f (restrictBool u B) = true ∧ g (restrictBool u R) = true) =
      ∑ k ∈ S, p k * (a k * b k) :=
    weightSliceProb_split_eq_sum hdisj hcover W (fun v => f v = true) (fun w => g w = true)
  have hf_sum : weightSliceProb W (fun u => f (restrictBool u B) = true) =
      ∑ k ∈ S, p k * a k := by
    have h1 := weightSliceProb_split_eq_sum hdisj hcover W (fun v => f v = true) (fun _ => True)
    have hcongr : weightSliceProb W (fun u => f (restrictBool u B) = true) =
        weightSliceProb W (fun u => f (restrictBool u B) = true ∧ True) :=
      weightSliceProb_congr W fun _ => by simp
    rw [hcongr, h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkR : W - k ≤ Fintype.card R := by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hk).2.2
    rw [weightSliceProb_true hkR, mul_one]
    rfl
  have hg_sum : weightSliceProb W (fun u => g (restrictBool u R) = true) =
      ∑ k ∈ S, p k * b k := by
    have h1 := weightSliceProb_split_eq_sum hdisj hcover W (fun _ => True) (fun w => g w = true)
    have hcongr : weightSliceProb W (fun u => g (restrictBool u R) = true) =
        weightSliceProb W (fun u => True ∧ g (restrictBool u R) = true) :=
      weightSliceProb_congr W fun _ => by simp
    rw [hcongr, h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkB : k ≤ Fintype.card B := by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hk).2.1
    rw [weightSliceProb_true hkB, one_mul]
    rfl
  have hp_sum : ∑ k ∈ S, p k = 1 := by
    have h1 := weightSliceProb_split_eq_sum hdisj hcover W (fun _ => True) (fun _ => True)
    have hcongr : weightSliceProb (α := α) W (fun _ => True) =
        weightSliceProb (α := α) W (fun _ => True ∧ True) :=
      weightSliceProb_congr W fun _ => by simp
    rw [← weightSliceProb_true hW, hcongr, h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkB : k ≤ Fintype.card B := by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hk).2.1
    have hkR : W - k ≤ Fintype.card R := by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hk).2.2
    rw [weightSliceProb_true hkB, weightSliceProb_true hkR, mul_one, mul_one]
  rw [hfg, hf_sum, hg_sum]
  refine chebyshev_sum_anti_mono_on S p a b ?_ hp_sum ?_ ?_
  · intro k _; dsimp only [p]; positivity
  · intro k₁ _ k₂ hk₂ h12
    have hk₂B : k₂ ≤ Fintype.card B := by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hk₂).2.1
    exact monotone_layerProb_mono f hf h12 hk₂B
  · intro k₁ hk₁ k₂ _ h12
    have hk₁R : W - k₁ ≤ Fintype.card R := by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hk₁).2.2
    exact monotone_layerProb_mono g hg (Nat.sub_le_sub_left h12 W) hk₁R

/-- **Theorem 3 (Two-Block NUOD, `Fin n` Boolean `&&` Form):**
For any partition `B ⊔ R = univ` of `Fin n`, any `W ≤ n`, and any monotone
`f : (B → Bool) → Bool` and `g : (R → Bool) → Bool`,
`weightSliceProb W (fun u => (f (u ∘ Subtype.val) && g (u ∘ Subtype.val)) = true) ≤
  weightSliceProb W (fun u => f (u ∘ Subtype.val) = true) *
    weightSliceProb W (fun u => g (u ∘ Subtype.val) = true)`. -/
theorem nuod_two_disjoint_monotone {n : ℕ}
    {B R : Finset (Fin n)} (hdisj : Disjoint B R) (hcover : B ∪ R = Finset.univ)
    {W : ℕ} (hW : W ≤ n)
    (f : (B → Bool) → Bool) (hf : IsMonotoneBool f)
    (g : (R → Bool) → Bool) (hg : IsMonotoneBool g) :
    weightSliceProb W (fun u : Fin n → Bool => (f (u ∘ Subtype.val) && g (u ∘ Subtype.val)) = true) ≤
      weightSliceProb W (fun u : Fin n → Bool => f (u ∘ Subtype.val) = true) *
        weightSliceProb W (fun u : Fin n → Bool => g (u ∘ Subtype.val) = true) := by
  have hcongr :
      weightSliceProb W
        (fun u : Fin n → Bool => (f (u ∘ Subtype.val) && g (u ∘ Subtype.val)) = true) =
      weightSliceProb W
        (fun u : Fin n → Bool => f (restrictBool u B) = true ∧ g (restrictBool u R) = true) :=
    weightSliceProb_congr W fun u => by simp [restrictBool]
  rw [hcongr]
  exact nuod_two_disjoint_monotone_and hdisj hcover (by simpa [Fintype.card_fin] using hW) f hf g hg

/-! ### Part 4: Multi-Block NUOD by Induction on Pairwise-Disjoint Blocks -/

/-- **Theorem 4 (General Finset-Indexed Multi-Block NUOD):**
For any finite family of blocks `B : ι → Finset α` pairwise disjoint on a subset `S : Finset ι`,
any monotone block predicates `f j : (B j → Bool) → Bool`, and any `W ≤ |α|`:
`P_W(∀ j ∈ S, f j (u|_{B j}) = true) ≤ ∏ j ∈ S, P_W(f j (u|_{B j}) = true)`. -/
theorem nuod_indexed_disjoint_monotone {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (S : Finset ι) {W : ℕ} (hW : W ≤ Fintype.card α)
    (B : ι → Finset α)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (f : (j : ι) → (B j → Bool) → Bool) (hf : ∀ j ∈ S, IsMonotoneBool (f j)) :
    weightSliceProb W (fun u : α → Bool => ∀ j ∈ S, f j (restrictBool u (B j)) = true) ≤
      ∏ j ∈ S, weightSliceProb W (fun u : α → Bool => f j (restrictBool u (B j)) = true) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.prod_empty]
    have hcongr : weightSliceProb (α := α) W (fun _ => True) = 1 := weightSliceProb_true hW
    exact hcongr.le
  | @insert a s ha ih =>
    let R₀ : Finset α := Finset.univ \ B a
    have hdisj₀ : Disjoint (B a) R₀ := Finset.disjoint_sdiff
    have hcover₀ : B a ∪ R₀ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, R₀, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      exact em (i ∈ B a)
    have hsub : ∀ j ∈ s, B j ⊆ R₀ := by
      intro j hj x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      have hne : j ≠ a := fun h => ha (h ▸ hj)
      have hdj : Disjoint (B j) (B a) :=
        hdisj j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a s) hne
      exact Finset.disjoint_left.mp hdj hx
    let g₀ : (R₀ → Bool) → Bool := fun w =>
      decide (∀ j : ι, (hj : j ∈ s) → f j (fun x => w ⟨x.1, hsub j hj x.2⟩) = true)
    have hg₀_mono : IsMonotoneBool g₀ := by
      intro w₁ w₂ hle hw₁
      simp only [g₀, decide_eq_true_eq] at hw₁ ⊢
      intro j hj
      refine hf j (Finset.mem_insert_of_mem hj) _ _ ?_ (hw₁ j hj)
      intro x hx
      exact hle ⟨x.1, hsub j hj x.2⟩ hx
    have hfa_mono : IsMonotoneBool (f a) := hf a (Finset.mem_insert_self a s)
    have hcongr_lhs :
        weightSliceProb W
          (fun u : α → Bool => ∀ j ∈ insert a s, f j (restrictBool u (B j)) = true) =
        weightSliceProb W
          (fun u : α → Bool =>
            f a (restrictBool u (B a)) = true ∧ g₀ (restrictBool u R₀) = true) := by
      refine weightSliceProb_congr W fun u => ?_
      simp only [Finset.mem_insert, forall_eq_or_imp, g₀, decide_eq_true_eq]
      rfl
    have hcongr_g₀ :
        weightSliceProb W (fun u : α → Bool => g₀ (restrictBool u R₀) = true) =
        weightSliceProb W (fun u : α → Bool => ∀ j ∈ s, f j (restrictBool u (B j)) = true) := by
      refine weightSliceProb_congr W fun u => ?_
      simp only [g₀, decide_eq_true_eq]
      rfl
    have htwo := nuod_two_disjoint_monotone_and hdisj₀ hcover₀ hW (f a) hfa_mono g₀ hg₀_mono
    have hih := ih
      (fun i hi j hj hij =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [hcongr_lhs, Finset.prod_insert ha]
    calc
      weightSliceProb W
          (fun u : α → Bool => f a (restrictBool u (B a)) = true ∧ g₀ (restrictBool u R₀) = true)
          ≤ weightSliceProb W (fun u : α → Bool => f a (restrictBool u (B a)) = true) *
              weightSliceProb W (fun u : α → Bool => g₀ (restrictBool u R₀) = true) := htwo
      _ = weightSliceProb W (fun u : α → Bool => f a (restrictBool u (B a)) = true) *
            weightSliceProb W (fun u : α → Bool => ∀ j ∈ s, f j (restrictBool u (B j)) = true) := by
          rw [hcongr_g₀]
      _ ≤ weightSliceProb W (fun u : α → Bool => f a (restrictBool u (B a)) = true) *
            ∏ j ∈ s, weightSliceProb W (fun u : α → Bool => f j (restrictBool u (B j)) = true) :=
          mul_le_mul_of_nonneg_left hih (weightSliceProb_nonneg W _)

/-- **Theorem 4 (`Fin k` Specialization: Multi-Block NUOD):**
For any `k` pairwise-disjoint blocks `B : Fin k → Finset (Fin n)`, monotone block predicates
`f j : (B j → Bool) → Bool`, and `W ≤ n`:
`weightSliceProb W (fun u => ∀ j, f j (restrictBool u (B j)) = true) ≤
  ∏ j : Fin k, weightSliceProb W (fun u => f j (restrictBool u (B j)) = true)`. -/
theorem nuod_finset_disjoint_monotone {n k : ℕ} {W : ℕ} (hW : W ≤ n)
    (B : Fin k → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (f : (j : Fin k) → (B j → Bool) → Bool) (hf : ∀ j, IsMonotoneBool (f j)) :
    weightSliceProb W (fun u : Fin n → Bool => ∀ j : Fin k, f j (restrictBool u (B j)) = true) ≤
      ∏ j : Fin k, weightSliceProb W (fun u : Fin n → Bool => f j (restrictBool u (B j)) = true) := by
  have h := nuod_indexed_disjoint_monotone (Finset.univ : Finset (Fin k))
    (by simpa [Fintype.card_fin] using hW) B (fun i _ j _ hij => hdisj hij) f (fun j _ => hf j)
  simpa using h

end PiHqc
