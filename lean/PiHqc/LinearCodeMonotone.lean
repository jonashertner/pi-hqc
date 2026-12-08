module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PiHqc.LymChebyshevNA
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PiHqc.LinearCodeMonotone: Binary Linear Code ML Monotonicity, Odd-`m` Parseval & 1-Block Bound

Proves:
1. **Linear-Code ML Monotonicity (`linearCodeMLFail_isMonotone`):**
   For ANY binary code `C ⊆ (β → Bool)`, the ML decoding failure predicate
   `linearCodeMLFail C e := ∃ c ∈ C, c ≠ 0 ∧ wt c ≤ 2 * overlap e c`
   is monotone increasing in `e` (`IsMonotoneBool (linearCodeMLFail C)`).
2. **Odd-`m` Parseval All-Ones Elimination (`all_ones_elim_odd_m`, `rmCodeMLFail_iff_weight64_odd_m`):**
   For duplicated Reed-Muller `RM(1, 7)^m` with odd `m` (e.g. `m ∈ {3, 5}` in HQC),
   whenever the all-ones codeword ties or beats `0`, some weight-`64 * m` codeword strictly
   beats `0`, so ML failure reduces exactly to the `254` weight-`64 * m` codewords.
3. **Exact Hypergeometric Tail & 1-Block Union Bound (`weightSliceProb_overlap_ge_eq_hypergeomTailProb`,
   `weightSliceProb_exists_overlap_ge_le`, `weightSliceProb_rmBlockFail_le`):**
   Exact hypergeometric tail formula for overlap with a fixed codeword of weight `d_min`,
   yielding `P_W(rmBlockFail m eB (u|_B)) ≤ min 1 (254 * hypergeomTailProb |α| W (64*m) (32*m))`.
-/

@[expose] public section

namespace PiHqc

open scoped BigOperators

/-! ### Part 1: Generic Binary Linear Code ML Failure & Monotonicity -/

/-- Overlap `|{i | e i = true ∧ c i = true}|` between two Boolean vectors. -/
def boolOverlap {β : Type*} [Fintype β] (e c : β → Bool) : ℕ :=
  (Finset.univ.filter (fun i => e i = true ∧ c i = true)).card

/-- Worst-case ML decoding failure predicate for a binary code `C ⊆ (β → Bool)`:
there exists a nonzero codeword `c ∈ C` with `wt c ≤ 2 * overlap e c`. -/
def linearCodeMLFail {β : Type*} [Fintype β] (C : Finset (β → Bool)) (e : β → Bool) : Bool :=
  decide (∃ c ∈ C, c ≠ (fun _ => false) ∧ boolWeight c ≤ 2 * boolOverlap e c)

lemma boolOverlap_mono_left {β : Type*} [Fintype β] {u v : β → Bool}
    (huv : ∀ i, u i = true → v i = true) (c : β → Bool) :
    boolOverlap u c ≤ boolOverlap v c := by
  unfold boolOverlap
  refine Finset.card_le_card fun i hi => ?_
  rcases Finset.mem_filter.mp hi with ⟨_, hu, hc⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv i hu, hc⟩

/-- **Monotonicity of Linear-Code ML Decoding Failure:**
For ANY binary code `C ⊆ (β → Bool)`, `linearCodeMLFail C` is monotone increasing in the error `e`. -/
theorem linearCodeMLFail_isMonotone {β : Type*} [Fintype β] (C : Finset (β → Bool)) :
    IsMonotoneBool (linearCodeMLFail C) := by
  intro u v huv hu
  simp only [linearCodeMLFail, decide_eq_true_eq] at hu ⊢
  rcases hu with ⟨c, hcC, hcne, hle⟩
  refine ⟨c, hcC, hcne, hle.trans ?_⟩
  exact Nat.mul_le_mul_left 2 (boolOverlap_mono_left huv c)

/-! ### Part 2: `ZMod 2` vs. `Bool` Hamming Weight & Restricted Weight Bridges -/

/-- Hamming weight of a binary vector over `ZMod 2`. -/
def hammingWeight {β : Type*} [Fintype β] (v : β → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

/-- Hamming distance between two binary vectors over `ZMod 2`. -/
def hammingDist {β : Type*} [Fintype β] (u v : β → ZMod 2) : ℕ :=
  hammingWeight (u + v)

/-- Restricted Hamming weight `wt(z|_c) = |{i | z i ≠ 0 ∧ c i ≠ 0}|`. -/
def restrictedWeight {β : Type*} [Fintype β] (z c : β → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => z i ≠ 0 ∧ c i ≠ 0)).card

/-- Convert `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (a : ZMod 2) : Bool := decide (a ≠ 0)

/-- Convert `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert a `ZMod 2` vector to a `Bool` vector. -/
def vecToBool {β : Type*} (z : β → ZMod 2) : β → Bool :=
  fun i => zmod2ToBool (z i)

/-- Convert a `Bool` vector to a `ZMod 2` vector. -/
def boolToVec {β : Type*} (e : β → Bool) : β → ZMod 2 :=
  fun i => boolToZMod2 (e i)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2ToBool_eq_true_iff (a : ZMod 2) : zmod2ToBool a = true ↔ a ≠ 0 := by
  simp [zmod2ToBool]

lemma boolToZMod2_ne_zero_iff (b : Bool) : boolToZMod2 b ≠ 0 ↔ b = true := by
  cases b <;> decide

lemma vecToBool_boolToVec {β : Type*} (e : β → Bool) :
    vecToBool (boolToVec e) = e := by
  funext i
  cases h : e i <;> simp [vecToBool, boolToVec, boolToZMod2, zmod2ToBool, h]

lemma boolToVec_vecToBool {β : Type*} (z : β → ZMod 2) :
    boolToVec (vecToBool z) = z := by
  funext i
  rcases zmod2_cases (z i) with h | h <;> simp [boolToVec, vecToBool, boolToZMod2, zmod2ToBool, h]

lemma boolWeight_vecToBool {β : Type*} [Fintype β] (z : β → ZMod 2) :
    boolWeight (vecToBool z) = hammingWeight z := by
  unfold boolWeight boolSupp hammingWeight
  refine congrArg Finset.card ?_
  ext i
  simp [vecToBool, zmod2ToBool]

lemma hammingWeight_boolToVec {β : Type*} [Fintype β] (e : β → Bool) :
    hammingWeight (boolToVec e) = boolWeight e := by
  rw [← boolWeight_vecToBool, vecToBool_boolToVec]

lemma boolOverlap_vecToBool {β : Type*} [Fintype β] (z c : β → ZMod 2) :
    boolOverlap (vecToBool z) (vecToBool c) = restrictedWeight z c := by
  unfold boolOverlap restrictedWeight
  refine congrArg Finset.card ?_
  ext i
  simp [vecToBool, zmod2ToBool]

lemma restrictedWeight_boolToVec {β : Type*} [Fintype β] (e : β → Bool) (c : β → ZMod 2) :
    restrictedWeight (boolToVec e) c = boolOverlap e (vecToBool c) := by
  rw [← boolOverlap_vecToBool, vecToBool_boolToVec]

lemma hammingWeight_add_eq {β : Type*} [Fintype β] (z c : β → ZMod 2) :
    hammingWeight (z + c) + 2 * restrictedWeight z c = hammingWeight z + hammingWeight c := by
  unfold hammingWeight restrictedWeight
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (z i) with hz | hz <;> rcases zmod2_cases (c i) with hc | hc <;>
    simp [hz, hc]
  decide

lemma hammingWeight_add_lt_iff {β : Type*} [Fintype β] (z c : β → ZMod 2) :
    hammingWeight (z + c) < hammingWeight z ↔ hammingWeight c < 2 * restrictedWeight z c := by
  have h := hammingWeight_add_eq z c
  omega

lemma hammingWeight_add_le_iff {β : Type*} [Fintype β] (z c : β → ZMod 2) :
    hammingWeight (z + c) ≤ hammingWeight z ↔ hammingWeight c ≤ 2 * restrictedWeight z c := by
  have h := hammingWeight_add_eq z c
  omega

lemma restrictedWeight_compl_add {β : Type*} [Fintype β] (z c : β → ZMod 2) :
    restrictedWeight z c + restrictedWeight z (fun i => 1 + c i) = hammingWeight z := by
  unfold restrictedWeight hammingWeight
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (z i) with hz | hz <;> rcases zmod2_cases (c i) with hc | hc <;>
    simp [hz, hc]
  decide

/-! ### Part 3: Duplicated Reed-Muller `RM(1, 7)^m` & Odd-`m` Parseval All-Ones Elimination -/

/-- Domain `F_2^7` of `RM(1, 7)` (cardinality `128`). -/
abbrev RM7Domain := Fin 7 → ZMod 2

/-- Message space `ZMod 2 × F_2^7` of `RM(1, 7)^m` (cardinality `256`). -/
abbrev RMBlockMsg := ZMod 2 × RM7Domain

/-- Binary vector on one duplicated `RM(1, 7)^m` block (length `128 * m`). -/
abbrev RMBlockVec (m : ℕ) := Fin m × RM7Domain → ZMod 2

/-- Inner product on `F_2^7`. -/
def dotRM7 (u x : RM7Domain) : ZMod 2 := ∑ i : Fin 7, u i * x i

lemma dotRM7_add_left (u₁ u₂ x : RM7Domain) :
    dotRM7 (u₁ + u₂) x = dotRM7 u₁ x + dotRM7 u₂ x := by
  unfold dotRM7
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotRM7_add_right (u x₁ x₂ : RM7Domain) :
    dotRM7 u (x₁ + x₂) = dotRM7 u x₁ + dotRM7 u x₂ := by
  unfold dotRM7
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotRM7_zero_left (x : RM7Domain) : dotRM7 0 x = 0 := by
  simp [dotRM7]

lemma dotRM7_zero_right (u : RM7Domain) : dotRM7 u 0 = 0 := by
  simp [dotRM7]

/-- Duplicated `RM(1, 7)^m` codeword for message `(a, u) ∈ ZMod 2 × F_2^7`. -/
def rmCodeword (m : ℕ) (msg : RMBlockMsg) : RMBlockVec m :=
  fun p => msg.1 + dotRM7 msg.2 p.2

/-- Boolean form of a duplicated `RM(1, 7)^m` codeword. -/
def rmCodewordBool (m : ℕ) (msg : RMBlockMsg) : (Fin m × RM7Domain) → Bool :=
  vecToBool (rmCodeword m msg)

/-- The finite codebook `RM(1, 7)^m` as a `Finset` of Boolean vectors. -/
def rmCodeBool (m : ℕ) : Finset ((Fin m × RM7Domain) → Bool) :=
  Finset.univ.image (rmCodewordBool m)

lemma rmCodeword_add (m : ℕ) (msg₁ msg₂ : RMBlockMsg) :
    rmCodeword m (msg₁ + msg₂) = rmCodeword m msg₁ + rmCodeword m msg₂ := by
  funext p
  simp only [rmCodeword, Prod.fst_add, Prod.snd_add, Pi.add_apply, dotRM7_add_left]
  ring

lemma rmCodeword_zero (m : ℕ) : rmCodeword m 0 = 0 := by
  funext p; simp [rmCodeword, dotRM7_zero_left]

lemma rmCodeword_all_ones (m : ℕ) : rmCodeword m (1, 0) = fun _ => 1 := by
  funext p; simp [rmCodeword, dotRM7_zero_left]

lemma card_rm7Domain : Fintype.card RM7Domain = 128 := by
  simp [RM7Domain]

lemma card_rmBlockMsg : Fintype.card RMBlockMsg = 256 := by
  simp [RMBlockMsg, RM7Domain]

/-- The `254` messages giving weight-`64 * m` codewords in `RM(1, 7)^m` (all `(a, u)` with `u ≠ 0`). -/
def rmWeight64Msgs : Finset RMBlockMsg :=
  Finset.univ.filter (fun msg => msg.2 ≠ 0)

private lemma card_filter_add_card_filter_not {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (p : γ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma rmWeight64Msgs_card : rmWeight64Msgs.card = 254 := by
  have hcompl : (Finset.univ.filter (fun msg : RMBlockMsg => msg.2 = 0)).card = 2 := by
    have heq : Finset.univ.filter (fun msg : RMBlockMsg => msg.2 = 0) =
        ({(0, 0), (1, 0)} : Finset RMBlockMsg) := by
      ext ⟨a, u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rcases zmod2_cases a with rfl | rfl <;> simp
    rw [heq]
    decide
  have hsum := card_filter_add_card_filter_not
    (Finset.univ : Finset RMBlockMsg) (fun msg => msg.2 = 0)
  have huniv : (Finset.univ : Finset RMBlockMsg).card = 256 := card_rmBlockMsg
  have hneq : Finset.univ.filter (fun msg : RMBlockMsg => ¬ msg.2 = 0) = rmWeight64Msgs := by
    ext x; simp [rmWeight64Msgs]
  rw [hneq] at hsum
  omega

private lemma card_affine_rm7_nonzero (a : ZMod 2) {u : RM7Domain} (hu : u ≠ 0) :
    (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x ≠ 0)).card = 64 := by
  have hex : ∃ i₀ : Fin 7, u i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hui₀ : u i₀ = 1 := by
    rcases zmod2_cases (u i₀) with h | h
    · exact absurd h hi₀
    · exact h
  let flip : RM7Domain → RM7Domain := fun x => x + Pi.single i₀ 1
  have hflip_inv : Function.Involutive flip := by
    intro x; funext j; dsimp only [flip]
    rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  have hflip_dot : ∀ x : RM7Domain, dotRM7 u (flip x) = dotRM7 u x + 1 := by
    intro x
    dsimp only [flip]
    rw [dotRM7_add_right]
    congr 1
    unfold dotRM7
    rw [Finset.sum_eq_single i₀]
    · simp [hui₀]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hbij : (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x ≠ 0)).card =
      (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x = 0)).card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hflip_dot]
      rcases zmod2_cases (a + dotRM7 u x) with h | h
      · exact absurd h hx
      · rw [← add_assoc, h]; decide
    · intro x₁ _ x₂ _ h
      have := congrArg flip h
      rwa [hflip_inv x₁, hflip_inv x₂] at this
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip_dot, ← add_assoc, hy]
      decide
  have hsum := card_filter_add_card_filter_not
    (Finset.univ : Finset RM7Domain) (fun x => a + dotRM7 u x = 0)
  have huniv : (Finset.univ : Finset RM7Domain).card = 128 := card_rm7Domain
  change (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x = 0)).card +
    (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x ≠ 0)).card =
      (Finset.univ : Finset RM7Domain).card at hsum
  omega

lemma hammingWeight_rmCodeword_nonzero (m : ℕ) {msg : RMBlockMsg} (hmsg : msg ∈ rmWeight64Msgs) :
    hammingWeight (rmCodeword m msg) = 64 * m := by
  have hu : msg.2 ≠ 0 := (Finset.mem_filter.mp hmsg).2
  unfold hammingWeight rmCodeword
  have hprod : (Finset.univ : Finset (Fin m × RM7Domain)).filter
      (fun p => msg.1 + dotRM7 msg.2 p.2 ≠ 0) =
      (Finset.univ : Finset (Fin m)) ×ˢ
        ((Finset.univ : Finset RM7Domain).filter (fun x => msg.1 + dotRM7 msg.2 x ≠ 0)) := by
    ext ⟨r, x⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_affine_rm7_nonzero msg.1 hu, Nat.mul_comm]

lemma boolWeight_rmCodewordBool_nonzero (m : ℕ) {msg : RMBlockMsg} (hmsg : msg ∈ rmWeight64Msgs) :
    boolWeight (rmCodewordBool m msg) = 64 * m := by
  rw [rmCodewordBool, boolWeight_vecToBool]
  exact hammingWeight_rmCodeword_nonzero m hmsg

lemma hammingWeight_rmCodeword_all_ones (m : ℕ) :
    hammingWeight (rmCodeword m (1, 0)) = 128 * m := by
  unfold hammingWeight
  rw [rmCodeword_all_ones]
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [hne, Fintype.card_prod, Nat.mul_comm]

/-- Multiplicative character `(-1)^<u, x>` on `F_2^7`. -/
def rmChar (u x : RM7Domain) : ℤ := if dotRM7 u x = 0 then 1 else -1

private lemma rmChar_mul (u x y : RM7Domain) : rmChar u x * rmChar u y = rmChar u (x + y) := by
  unfold rmChar
  rw [dotRM7_add_right]
  rcases zmod2_cases (dotRM7 u x) with hx | hx <;>
    rcases zmod2_cases (dotRM7 u y) with hy | hy <;>
    simp [hx, hy]
  decide

private lemma sum_rmChar (x : RM7Domain) :
    (∑ u : RM7Domain, rmChar u x) = if x = 0 then 128 else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [rmChar, dotRM7_zero_right]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i₀ : Fin 7, x i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hxi₀ : x i₀ = 1 := by
      rcases zmod2_cases (x i₀) with h | h
      · exact absurd h hi₀
      · exact h
    let flip : RM7Domain → RM7Domain := fun u => u + Pi.single i₀ 1
    have hflip_inv : Function.Involutive flip := by
      intro u; funext j; dsimp only [flip]
      rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    have hflip_char : ∀ u : RM7Domain, rmChar (flip u) x = -rmChar u x := by
      intro u
      have hdot : dotRM7 (flip u) x = dotRM7 u x + 1 := by
        dsimp only [flip]
        rw [dotRM7_add_left]
        congr 1
        unfold dotRM7
        rw [Finset.sum_eq_single i₀]
        · simp [hxi₀]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      unfold rmChar
      rw [hdot]
      rcases zmod2_cases (dotRM7 u x) with h | h <;> simp [h]
      decide
    have hsum_neg : (∑ u : RM7Domain, rmChar u x) = -(∑ u : RM7Domain, rmChar u x) := by
      calc
        ∑ u : RM7Domain, rmChar u x
            = ∑ u : RM7Domain, rmChar (flip u) x :=
              (Equiv.sum_comp (Equiv.ofBijective flip hflip_inv.bijective)
                (fun u => rmChar u x)).symm
        _ = ∑ u : RM7Domain, (-rmChar u x) := Finset.sum_congr rfl fun u _ => hflip_char u
        _ = -(∑ u : RM7Domain, rmChar u x) := by rw [Finset.sum_neg_distrib]
    omega

/-- Walsh-Hadamard transform on `F_2^7`. -/
def wht (Z : RM7Domain → ℤ) (u : RM7Domain) : ℤ :=
  ∑ x : RM7Domain, rmChar u x * Z x

/-- Parseval's identity on `F_2^7`: `∑ u, (wht Z u)^2 = 128 * ∑ x, (Z x)^2`. -/
theorem parseval_rm7 (Z : RM7Domain → ℤ) :
    (∑ u : RM7Domain, (wht Z u) ^ 2) = 128 * ∑ x : RM7Domain, (Z x) ^ 2 := by
  calc
    ∑ u : RM7Domain, (wht Z u) ^ 2
        = ∑ u : RM7Domain, (∑ x : RM7Domain, rmChar u x * Z x) *
            (∑ y : RM7Domain, rmChar u y * Z y) := by
          refine Finset.sum_congr rfl fun u _ => by rw [sq]; rfl
    _ = ∑ u : RM7Domain, ∑ x : RM7Domain, ∑ y : RM7Domain,
          (rmChar u (x + y) * (Z x * Z y)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← rmChar_mul]; ring
    _ = ∑ x : RM7Domain, ∑ y : RM7Domain,
          ((∑ u : RM7Domain, rmChar u (x + y)) * (Z x * Z y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    _ = ∑ x : RM7Domain, (128 * (Z x) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · have hx0 : x + x = 0 := funext fun i => zmod2_add_self (x i)
            rw [hx0, sum_rmChar]; simp [sq]
          · intro y _ hyx
            have hne : x + y ≠ 0 := by
              intro h
              have hxy : y = x := by
                funext i
                have hi := congrFun h i
                simp only [Pi.add_apply, Pi.zero_apply] at hi
                rcases zmod2_cases (x i) with hxi | hxi <;>
                  rcases zmod2_cases (y i) with hyi | hyi <;>
                  simp_all
              exact hyx hxy
            rw [sum_rmChar]; simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
    _ = 128 * ∑ x : RM7Domain, (Z x) ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Folded integer vector `Z_x = m - 2 * ∑_{r=0}^{m-1} z_{r, x}` for ML decoding of `RM(1, 7)^m`. -/
def foldZ {m : ℕ} (z : RMBlockVec m) (x : RM7Domain) : ℤ :=
  (m : ℤ) - 2 * ∑ r : Fin m, if z (r, x) = 0 then (0 : ℤ) else 1

private lemma foldZ_eq_sum {m : ℕ} (z : RMBlockVec m) (x : RM7Domain) :
    foldZ z x = ∑ r : Fin m, if z (r, x) = 0 then (1 : ℤ) else -1 := by
  unfold foldZ
  have h1 : (m : ℤ) = ∑ _r : Fin m, (1 : ℤ) := by simp
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> norm_num

private lemma foldZ_sq_ge_one_of_odd {m : ℕ} (hm : Odd m) (z : RMBlockVec m) (x : RM7Domain) :
    1 ≤ (foldZ z x) ^ 2 := by
  rcases hm with ⟨k, rfl⟩
  unfold foldZ
  set s : ℤ := ∑ r : Fin (2 * k + 1), if z (r, x) = 0 then (0 : ℤ) else 1
  have hne : ((2 * k + 1 : ℕ) : ℤ) - 2 * s ≠ 0 := by
    push_cast; omega
  have habs : 1 ≤ |((2 * k + 1 : ℕ) : ℤ) - 2 * s| := Int.one_le_abs hne
  have hsq : (1 : ℤ) ^ 2 ≤ |((2 * k + 1 : ℕ) : ℤ) - 2 * s| ^ 2 :=
    pow_le_pow_left₀ (by decide) habs 2
  simpa [sq_abs] using hsq

private lemma sum_pm_eq_card_sub_two_wt {β : Type*} [Fintype β] (v : β → ZMod 2) :
    (∑ i : β, if v i = 0 then (1 : ℤ) else -1) =
      (Fintype.card β : ℤ) - 2 * (hammingWeight v : ℤ) := by
  unfold hammingWeight
  have h1 : (Fintype.card β : ℤ) = ∑ _i : β, (1 : ℤ) := by simp
  have h2 : (Finset.univ.filter (fun i => v i ≠ 0)).card =
      ∑ i : β, if v i ≠ 0 then (1 : ℕ) else 0 := by rw [Finset.card_filter]
  rw [h1, h2]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hv : v i = 0 <;> simp [hv]

private lemma wht_foldZ_eq_zero_msg {m : ℕ} (z : RMBlockVec m) (u : RM7Domain) :
    wht (foldZ z) u = 128 * (m : ℤ) - 2 * (hammingWeight (z + rmCodeword m (0, u)) : ℤ) := by
  unfold wht
  have hcard : (Fintype.card (Fin m × RM7Domain) : ℤ) = 128 * (m : ℤ) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_rm7Domain]; push_cast; ring
  rw [← hcard, ← sum_pm_eq_card_sub_two_wt (z + rmCodeword m (0, u))]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [foldZ_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [rmChar, Pi.add_apply, rmCodeword, zero_add]
  rcases zmod2_cases (z (r, x)) with hz | hz <;>
    rcases zmod2_cases (dotRM7 u x) with hd | hd <;>
    simp [hz, hd]
  decide

private lemma neg_wht_foldZ_eq_one_msg {m : ℕ} (z : RMBlockVec m) (u : RM7Domain) :
    -wht (foldZ z) u = 128 * (m : ℤ) - 2 * (hammingWeight (z + rmCodeword m (1, u)) : ℤ) := by
  unfold wht
  have hcard : (Fintype.card (Fin m × RM7Domain) : ℤ) = 128 * (m : ℤ) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_rm7Domain]; push_cast; ring
  rw [← hcard, ← sum_pm_eq_card_sub_two_wt (z + rmCodeword m (1, u))]
  rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [foldZ_eq_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [rmChar, Pi.add_apply, rmCodeword]
  rcases zmod2_cases (z (r, x)) with hz | hz <;>
    rcases zmod2_cases (dotRM7 u x) with hd | hd <;>
    simp [hz, hd] <;> decide

/-- **Odd-`m` Parseval All-Ones Elimination (Unconditional):**
For odd `m` (e.g. `m = 3` in HQC-128, `m = 5` in HQC-192/256) and ANY block error `z`,
if `64 * m ≤ hammingWeight z` (the all-ones codeword ties or beats `0`), then there exists
a weight-`64 * m` codeword `msg ∈ rmWeight64Msgs` with strictly `32 * m < restrictedWeight z (rmCodeword m msg)`. -/
theorem all_ones_elim_odd_m {m : ℕ} (hm : Odd m) (z : RMBlockVec m)
    (hwt : 64 * m ≤ hammingWeight z) :
    ∃ msg ∈ rmWeight64Msgs, 32 * m < restrictedWeight z (rmCodeword m msg) := by
  by_cases hgt : 64 * m < hammingWeight z
  · let u0 : RM7Domain := Pi.single 0 1
    have hu0 : u0 ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp only [u0, Pi.single_eq_same, Pi.zero_apply] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    have hmem0 : ((0 : ZMod 2), u0) ∈ rmWeight64Msgs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
    have hmem1 : ((1 : ZMod 2), u0) ∈ rmWeight64Msgs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
    have hcompl : rmCodeword m (1, u0) = fun p => 1 + rmCodeword m (0, u0) p := by
      funext p; simp [rmCodeword]
    have hsum := restrictedWeight_compl_add z (rmCodeword m (0, u0))
    rw [← hcompl] at hsum
    by_cases h1 : 32 * m < restrictedWeight z (rmCodeword m (0, u0))
    · exact ⟨(0, u0), hmem0, h1⟩
    · exact ⟨(1, u0), hmem1, by omega⟩
  · have heq : hammingWeight z = 64 * m := by omega
    have hS0 : wht (foldZ z) 0 = 0 := by
      have h := wht_foldZ_eq_zero_msg z 0
      change wht (foldZ z) 0 = 128 * (m : ℤ) - 2 * (hammingWeight (z + rmCodeword m 0) : ℤ) at h
      rw [rmCodeword_zero, add_zero, heq] at h
      omega
    have hpars := parseval_rm7 (foldZ z)
    have hsum_ge : 128 * 128 ≤ ∑ u : RM7Domain, (wht (foldZ z) u) ^ 2 := by
      rw [hpars]
      have hge1 : (128 : ℤ) ≤ ∑ x : RM7Domain, (foldZ z x) ^ 2 := by
        have h1 : (128 : ℤ) = ∑ _x : RM7Domain, (1 : ℤ) := by simp
        rw [h1]
        exact Finset.sum_le_sum fun x _ => foldZ_sq_ge_one_of_odd hm z x
      omega
    have hex_u : ∃ u : RM7Domain, u ≠ 0 ∧ wht (foldZ z) u ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ u : RM7Domain, (wht (foldZ z) u) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u = 0
        · subst hu; simp [hS0]
        · simp [hall u hu]
      omega
    obtain ⟨u, hu_ne, hSu_ne⟩ := hex_u
    have hmem0 : ((0 : ZMod 2), u) ∈ rmWeight64Msgs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne⟩
    have hmem1 : ((1 : ZMod 2), u) ∈ rmWeight64Msgs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne⟩
    rcases lt_or_gt_of_ne hSu_ne with hneg | hpos
    · refine ⟨(1, u), hmem1, ?_⟩
      have h1 := neg_wht_foldZ_eq_one_msg z u
      have hlt : hammingWeight (z + rmCodeword m (1, u)) < hammingWeight z := by omega
      rw [hammingWeight_add_lt_iff, hammingWeight_rmCodeword_nonzero m hmem1] at hlt
      omega
    · refine ⟨(0, u), hmem0, ?_⟩
      have h1 := wht_foldZ_eq_zero_msg z u
      have hlt : hammingWeight (z + rmCodeword m (0, u)) < hammingWeight z := by omega
      rw [hammingWeight_add_lt_iff, hammingWeight_rmCodeword_nonzero m hmem0] at hlt
      omega

/-- For odd `m`, `linearCodeMLFail (rmCodeBool m) e` holds if and only if some weight-`64 * m`
codeword `msg ∈ rmWeight64Msgs` has overlap at least `32 * m` with `e`. -/
theorem rmCodeMLFail_iff_weight64_odd_m {m : ℕ} (hm : Odd m) (e : (Fin m × RM7Domain) → Bool) :
    linearCodeMLFail (rmCodeBool m) e = true ↔
      ∃ msg ∈ rmWeight64Msgs, 32 * m ≤ boolOverlap e (rmCodewordBool m msg) := by
  simp only [linearCodeMLFail, decide_eq_true_eq, rmCodeBool, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨c, ⟨msg, rfl⟩, hcne, hle⟩
    by_cases hu : msg.2 = 0
    · rcases msg with ⟨a, u⟩
      dsimp only at hu
      subst hu
      rcases zmod2_cases a with rfl | rfl
      · exfalso
        apply hcne
        funext p
        change zmod2ToBool (rmCodeword m 0 p) = false
        rw [rmCodeword_zero]
        simp [zmod2ToBool]
      · have hwt1 : boolWeight (rmCodewordBool m (1, 0)) = 128 * m := by
          rw [rmCodewordBool, boolWeight_vecToBool]
          exact hammingWeight_rmCodeword_all_ones m
        have hov1 : boolOverlap e (rmCodewordBool m (1, 0)) = boolWeight e := by
          unfold boolOverlap boolWeight boolSupp
          congr 1
          ext p
          have h1 : rmCodewordBool m (1, 0) p = true := by
            change zmod2ToBool (rmCodeword m (1, 0) p) = true
            rw [rmCodeword_all_ones]
            simp [zmod2ToBool]
          simp [h1]
        rw [hwt1, hov1] at hle
        have hwt_z : 64 * m ≤ hammingWeight (boolToVec e) := by
          rw [hammingWeight_boolToVec]; omega
        obtain ⟨msg', hmsg', hlt⟩ := all_ones_elim_odd_m hm (boolToVec e) hwt_z
        rw [restrictedWeight_boolToVec] at hlt
        exact ⟨msg', hmsg', hlt.le⟩
    · have hmem : msg ∈ rmWeight64Msgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [boolWeight_rmCodewordBool_nonzero m hmem] at hle
      exact ⟨msg, hmem, by omega⟩
  · rintro ⟨msg, hmsg, hle⟩
    refine ⟨rmCodewordBool m msg, ⟨msg, rfl⟩, ?_, ?_⟩
    · intro hzero
      have hw : boolWeight (rmCodewordBool m msg) = 64 * m :=
        boolWeight_rmCodewordBool_nonzero m hmsg
      have hw0 : boolWeight (fun _ : Fin m × RM7Domain => false) = 0 := by
        simp [boolWeight, boolSupp]
      rw [hzero, hw0] at hw
      rcases hm with ⟨k, rfl⟩
      omega
    · rw [boolWeight_rmCodewordBool_nonzero m hmsg]
      omega

/-- Exact ML block decoding failure for `RM(1, 7)^m` on transmitted message `c0` and error `z`
under an arbitrary deterministic tie-breaking rank `tieRank : RMBlockMsg → ℕ`. -/
def rmMLBlockDecodeFail (m : ℕ) (tieRank : RMBlockMsg → ℕ) (c0 : RMBlockMsg)
    (z : RMBlockVec m) : Prop :=
  ∃ c1 : RMBlockMsg, c1 ≠ c0 ∧
    (hammingDist (rmCodeword m c0 + z) (rmCodeword m c1) < hammingWeight z ∨
      (hammingDist (rmCodeword m c0 + z) (rmCodeword m c1) = hammingWeight z ∧
        tieRank c1 < tieRank c0))

instance instDecidableRmMLBlockDecodeFail (m : ℕ) (tieRank : RMBlockMsg → ℕ)
    (c0 : RMBlockMsg) (z : RMBlockVec m) : Decidable (rmMLBlockDecodeFail m tieRank c0 z) :=
  Fintype.decidableExistsFintype

/-- Any actual ML decoding failure (under any transmitted codeword `c0` and any tie-breaker
`tieRank`) implies `linearCodeMLFail (rmCodeBool m) (vecToBool z) = true`. -/
theorem rmMLBlockDecodeFail_implies_linearCodeMLFail {m : ℕ} (hm : 0 < m)
    (tieRank : RMBlockMsg → ℕ) (c0 : RMBlockMsg) (z : RMBlockVec m)
    (hfail : rmMLBlockDecodeFail m tieRank c0 z) :
    linearCodeMLFail (rmCodeBool m) (vecToBool z) = true := by
  rcases hfail with ⟨c1, hcne, hcmp⟩
  have hle_dist : hammingDist (rmCodeword m c0 + z) (rmCodeword m c1) ≤ hammingWeight z := by
    rcases hcmp with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have htrans : hammingDist (rmCodeword m c0 + z) (rmCodeword m c1) =
      hammingWeight (z + rmCodeword m (c1 + c0)) := by
    unfold hammingDist
    congr 1
    funext p
    rw [rmCodeword_add]
    simp only [Pi.add_apply]
    have hself : rmCodeword m c0 p + rmCodeword m c0 p = 0 := zmod2_add_self _
    calc
      rmCodeword m c0 p + z p + rmCodeword m c1 p
          = z p + rmCodeword m c1 p + rmCodeword m c0 p := by ring
      _ = z p + (rmCodeword m c1 p + rmCodeword m c0 p) := by ring
  rw [htrans, hammingWeight_add_le_iff] at hle_dist
  have hd_ne : c1 + c0 ≠ 0 := by
    intro h0
    apply hcne
    have hadd : c1 + c0 + c0 = c0 := by rw [h0, zero_add]
    have hc00 : c0 + c0 = 0 := by
      ext
      · exact zmod2_add_self c0.1
      · exact zmod2_add_self (c0.2 _)
    rwa [add_assoc, hc00, add_zero] at hadd
  have hcw_ne : rmCodewordBool m (c1 + c0) ≠ fun _ => false := by
    intro hzero
    have hw0 : boolWeight (rmCodewordBool m (c1 + c0)) = 0 := by
      rw [hzero]; simp [boolWeight, boolSupp]
    rw [rmCodewordBool, boolWeight_vecToBool] at hw0
    by_cases hu : (c1 + c0).2 = 0
    · have ha : (c1 + c0).1 = 1 := by
        rcases zmod2_cases (c1 + c0).1 with h0 | h1
        · exfalso; exact hd_ne (Prod.ext h0 hu)
        · exact h1
      have hpair : c1 + c0 = (1, 0) := Prod.ext ha hu
      rw [hpair, hammingWeight_rmCodeword_all_ones] at hw0
      omega
    · have hmem : c1 + c0 ∈ rmWeight64Msgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [hammingWeight_rmCodeword_nonzero m hmem] at hw0
      omega
  simp only [linearCodeMLFail, decide_eq_true_eq, rmCodeBool, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine ⟨rmCodewordBool m (c1 + c0), ⟨c1 + c0, rfl⟩, hcw_ne, ?_⟩
  rw [rmCodewordBool, boolWeight_vecToBool, boolOverlap_vecToBool]
  exact hle_dist

/-! ### Part 4: Exact Hypergeometric Tail Probability & 1-Block Union Bound -/

/-- Exact hypergeometric upper-tail probability:
probability that a uniform weight-`W` binary vector of length `n` has overlap at least `t`
with a fixed weight-`d` subset. -/
def hypergeomTailProb (n W d t : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc t (min W d), (d.choose k * (n - d).choose (W - k) : ℚ)) / (n.choose W : ℚ)

lemma hypergeomTailProb_nonneg (n W d t : ℕ) :
    0 ≤ hypergeomTailProb n W d t := by
  unfold hypergeomTailProb
  refine div_nonneg (Finset.sum_nonneg fun k _ => by positivity) (Nat.cast_nonneg _)

lemma boolWeight_restrictBool_eq_inter {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → Bool) (T : Finset α) :
    boolWeight (restrictBool u T) = (boolSupp u ∩ T).card := by
  unfold boolWeight
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_inter.mpr ⟨(mem_boolSupp_iff u x.1).mpr ((mem_boolSupp_iff _ x).mp hx), x.2⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hiu, hiT⟩
    exact ⟨⟨i, hiT⟩, (mem_boolSupp_iff _ _).mpr ((mem_boolSupp_iff u i).mp hiu), rfl⟩

/-- **Exact Hypergeometric Tail Law on Weight Slices:**
For any subset `T ⊆ α` and any `W, t : ℕ`, the exact probability on `weightSlice α W` that
`|(boolSupp u) ∩ T| ≥ t` equals `hypergeomTailProb |α| W |T| t`. -/
theorem weightSliceProb_overlap_ge_eq_hypergeomTailProb {α : Type*} [Fintype α] [DecidableEq α]
    (W t : ℕ) (T : Finset α) :
    weightSliceProb W (fun u : α → Bool => t ≤ (boolSupp u ∩ T).card) =
      hypergeomTailProb (Fintype.card α) W T.card t := by
  let R : Finset α := Finset.univ \ T
  have hdisj : Disjoint T R := Finset.disjoint_sdiff
  have hcover : T ∪ R = Finset.univ := by
    ext i
    simp only [Finset.mem_union, R, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact em (i ∈ T)
  have hRcard : R.card = Fintype.card α - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hcongr : weightSliceProb W (fun u : α → Bool => t ≤ (boolSupp u ∩ T).card) =
      weightSliceProb W (fun u : α → Bool => t ≤ boolWeight (restrictBool u T) ∧ True) := by
    refine weightSliceProb_congr W fun u => ?_
    rw [boolWeight_restrictBool_eq_inter u T]
    simp
  rw [hcongr]
  unfold weightSliceProb hypergeomTailProb
  rw [splitWeightSlice_card hdisj hcover W (fun v => t ≤ boolWeight v) (fun _ => True)]
  have hsum_nat :
      (∑ k ∈ Finset.range (W + 1),
        ((weightSlice T k).filter (fun v => t ≤ boolWeight v)).card *
          ((weightSlice R (W - k)).filter (fun _ => True)).card) =
      ∑ k ∈ Finset.Icc t (min W T.card),
        T.card.choose k * (Fintype.card α - T.card).choose (W - k) := by
    have hstep1 :
        (∑ k ∈ Finset.range (W + 1),
          ((weightSlice T k).filter (fun v => t ≤ boolWeight v)).card *
            ((weightSlice R (W - k)).filter (fun _ => True)).card) =
        ∑ k ∈ Finset.range (W + 1),
          (if t ≤ k then T.card.choose k else 0) *
            (Fintype.card α - T.card).choose (W - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hR : ((weightSlice R (W - k)).filter (fun _ => True)).card =
          (Fintype.card α - T.card).choose (W - k) := by
        rw [Finset.filter_true, weightSlice_card, Fintype.card_coe, hRcard]
      rw [hR]
      congr 1
      by_cases htk : t ≤ k
      · rw [ite_eq_left htk]
        have hfilt : (weightSlice T k).filter (fun v => t ≤ boolWeight v) = weightSlice T k := by
          refine Finset.filter_true_of_mem fun v hv => ?_
          have hvW : boolWeight v = k := (Finset.mem_filter.mp hv).2
          omega
        rw [hfilt, weightSlice_card, Fintype.card_coe]
      · rw [ite_eq_right htk]
        have hfilt : (weightSlice T k).filter (fun v => t ≤ boolWeight v) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
          rcases Finset.mem_filter.mp hv with ⟨hvSlice, hvge⟩
          have hvW : boolWeight v = k := (Finset.mem_filter.mp hvSlice).2
          omega
        rw [hfilt, Finset.card_empty]
    rw [hstep1]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨_, hkle⟩
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      rcases Finset.mem_sdiff.mp hk with ⟨hkr, hknot⟩
      have hkW : k ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
      by_cases htk : t ≤ k
      · have hkgt : T.card < k := by
          by_contra hle
          exact hknot (Finset.mem_Icc.mpr ⟨htk, le_min hkW (by omega)⟩)
        simp [htk, Nat.choose_eq_zero_of_lt hkgt]
      · simp [htk]
    · intro k hk
      have htk : t ≤ k := (Finset.mem_Icc.mp hk).1
      simp [htk]
  rw [hsum_nat]
  push_cast
  rfl

/-- **1-Block Hypergeometric Union Bound (Generic Constant-Weight Codeword Family):**
For any block `B ⊆ α`, any family `C_nz` of codewords on `B` all having Hamming weight `d_min`,
and any overlap threshold `t`:
`weightSliceProb W (∃ c ∈ C_nz, t ≤ overlap (u|_B) c) ≤ |C_nz| * hypergeomTailProb |α| W d_min t`. -/
theorem weightSliceProb_exists_overlap_ge_le {α : Type*} [Fintype α] [DecidableEq α]
    (W d_min t : ℕ) (B : Finset α) (C_nz : Finset (B → Bool))
    (hd : ∀ c ∈ C_nz, boolWeight c = d_min) :
    weightSliceProb W
        (fun u : α → Bool => ∃ c ∈ C_nz, t ≤ boolOverlap (restrictBool u B) c) ≤
      (C_nz.card : ℚ) * hypergeomTailProb (Fintype.card α) W d_min t := by
  have hunion := weightSliceProb_exists_le_sum (α := α) W C_nz
    (fun c u => t ≤ boolOverlap (restrictBool u B) c)
  refine hunion.trans ?_
  have hterm : ∀ c ∈ C_nz,
      weightSliceProb W (fun u : α → Bool => t ≤ boolOverlap (restrictBool u B) c) =
        hypergeomTailProb (Fintype.card α) W d_min t := by
    intro c hc
    let T_c : Finset α := (boolSupp c).map ⟨Subtype.val, Subtype.val_injective⟩
    have hTcard : T_c.card = d_min := by
      rw [Finset.card_map]
      exact hd c hc
    have hov : ∀ u : α → Bool,
        boolOverlap (restrictBool u B) c = (boolSupp u ∩ T_c).card := by
      intro u
      unfold boolOverlap
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hux, hcx⟩
        refine Finset.mem_inter.mpr ⟨(mem_boolSupp_iff u x.1).mpr hux, ?_⟩
        exact Finset.mem_map.mpr ⟨x, (mem_boolSupp_iff c x).mpr hcx, rfl⟩
      · intro x₁ _ x₂ _ h
        exact Subtype.ext h
      · intro i hi
        rcases Finset.mem_inter.mp hi with ⟨hiu, hiT⟩
        rcases Finset.mem_map.mp hiT with ⟨x, hx, rfl⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · exact (mem_boolSupp_iff u x.1).mp hiu
        · exact (mem_boolSupp_iff c x).mp hx
    have hcongr :
        weightSliceProb W (fun u : α → Bool => t ≤ boolOverlap (restrictBool u B) c) =
        weightSliceProb W (fun u : α → Bool => t ≤ (boolSupp u ∩ T_c).card) :=
      weightSliceProb_congr W fun u => by rw [hov u]
    rw [hcongr, weightSliceProb_overlap_ge_eq_hypergeomTailProb W t T_c, hTcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- `RM(1, 7)^m` ML failure predicate on a block `B` equipped with coordinate identification
`eB : B ≃ Fin m × RM7Domain`. -/
def rmBlockFail (m : ℕ) {α : Type*} {B : Finset α}
    (eB : B ≃ Fin m × RM7Domain) (v : B → Bool) : Bool :=
  linearCodeMLFail (rmCodeBool m) (v ∘ eB.symm)

/-- `rmBlockFail m eB` is monotone increasing on `B → Bool`. -/
theorem rmBlockFail_isMonotone (m : ℕ) {α : Type*} {B : Finset α}
    (eB : B ≃ Fin m × RM7Domain) :
    IsMonotoneBool (rmBlockFail m eB) := by
  intro u v huv hu
  refine linearCodeMLFail_isMonotone (rmCodeBool m) (u ∘ eB.symm) (v ∘ eB.symm) ?_ hu
  intro p hp
  exact huv (eB.symm p) hp

private lemma boolOverlap_comp_equiv {β γ : Type*} [Fintype β] [Fintype γ]
    (e : β ≃ γ) (u c : γ → Bool) :
    boolOverlap (u ∘ e) (c ∘ e) = boolOverlap u c := by
  unfold boolOverlap
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simpa using hy

/-- **1-Block `RM(1, 7)^m` Hypergeometric Union Bound (Odd `m`):**
For odd `m`, any block `B ⊆ α` with `eB : B ≃ Fin m × RM7Domain`, and any `W ≤ |α|`:
`weightSliceProb W (fun u => rmBlockFail m eB (restrictBool u B) = true) ≤
  min 1 (254 * hypergeomTailProb |α| W (64 * m) (32 * m))`. -/
theorem weightSliceProb_rmBlockFail_le {α : Type*} [Fintype α] [DecidableEq α]
    {m W : ℕ} (hm : Odd m) (hW : W ≤ Fintype.card α)
    {B : Finset α} (eB : B ≃ Fin m × RM7Domain) :
    weightSliceProb W (fun u : α → Bool => rmBlockFail m eB (restrictBool u B) = true) ≤
      min 1 (254 * hypergeomTailProb (Fintype.card α) W (64 * m) (32 * m)) := by
  refine le_min (weightSliceProb_le_one hW _) ?_
  let C_nz : Finset (B → Bool) := rmWeight64Msgs.image (fun msg => rmCodewordBool m msg ∘ eB)
  have hC_card : (C_nz.card : ℚ) ≤ 254 := by
    have hle : C_nz.card ≤ rmWeight64Msgs.card := Finset.card_image_le
    rw [rmWeight64Msgs_card] at hle
    exact_mod_cast hle
  have hC_wt : ∀ c ∈ C_nz, boolWeight c = 64 * m := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨msg, hmsg, rfl⟩
    rw [boolWeight_comp_equiv eB (rmCodewordBool m msg)]
    exact boolWeight_rmCodewordBool_nonzero m hmsg
  have hcongr :
      weightSliceProb W (fun u : α → Bool => rmBlockFail m eB (restrictBool u B) = true) =
      weightSliceProb W
        (fun u : α → Bool => ∃ c ∈ C_nz, 32 * m ≤ boolOverlap (restrictBool u B) c) := by
    refine weightSliceProb_congr W fun u => ?_
    rw [rmBlockFail, rmCodeMLFail_iff_weight64_odd_m hm]
    constructor
    · rintro ⟨msg, hmsg, hov⟩
      refine ⟨rmCodewordBool m msg ∘ eB, Finset.mem_image.mpr ⟨msg, hmsg, rfl⟩, ?_⟩
      have heq : boolOverlap (restrictBool u B ∘ eB.symm) (rmCodewordBool m msg) =
          boolOverlap (restrictBool u B) (rmCodewordBool m msg ∘ eB) := by
        have h := boolOverlap_comp_equiv eB.symm (restrictBool u B) (rmCodewordBool m msg ∘ eB)
        simpa [Function.comp_assoc] using h
      rwa [← heq]
    · rintro ⟨c, hc, hov⟩
      rcases Finset.mem_image.mp hc with ⟨msg, hmsg, rfl⟩
      refine ⟨msg, hmsg, ?_⟩
      have heq : boolOverlap (restrictBool u B ∘ eB.symm) (rmCodewordBool m msg) =
          boolOverlap (restrictBool u B) (rmCodewordBool m msg ∘ eB) := by
        have h := boolOverlap_comp_equiv eB.symm (restrictBool u B) (rmCodewordBool m msg ∘ eB)
        simpa [Function.comp_assoc] using h
      rwa [heq]
  rw [hcongr]
  calc
    weightSliceProb W
        (fun u : α → Bool => ∃ c ∈ C_nz, 32 * m ≤ boolOverlap (restrictBool u B) c)
        ≤ (C_nz.card : ℚ) * hypergeomTailProb (Fintype.card α) W (64 * m) (32 * m) :=
          weightSliceProb_exists_overlap_ge_le W (64 * m) (32 * m) B C_nz hC_wt
    _ ≤ 254 * hypergeomTailProb (Fintype.card α) W (64 * m) (32 * m) :=
          mul_le_mul_of_nonneg_right hC_card (hypergeomTailProb_nonneg _ _ _ _)

end PiHqc
