module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Ring

/-!
# PiHqc.TriangleWeight: Deterministic Raw-Cyclic Weight Bound (Zero Weak Keys)

Proves the exact deterministic triangle inequality on the raw cyclic polynomial ring
`F_2[X] / (X^n - 1)`, represented as coefficient maps `ZMod n → ZMod 2`:
1. `hammingWeight_add_le`: `polyWeight (u + v) ≤ polyWeight u + polyWeight v`.
2. `hammingWeight_conv_le`: `polyWeight (cyclicConv a b) ≤ polyWeight a * polyWeight b`.
3. `piHqc_error_weight_le`: For EVERY `x, y, r1, r2, e` with weight budgets `(w, wr, we)`,
   `polyWeight (cyclicConv x r2 + cyclicConv y r1 + e) ≤ 2 * w * wr + we`.

This eliminates weak keys unconditionally: the bound holds deterministically for all
inputs, with no distribution or independence assumption on `(x, y, r1, r2, e)`.
-/

@[expose] public section

namespace PiHqc

open scoped BigOperators

/-- Elements of the raw cyclic ring `F_2[X] / (X^n - 1)` represented as maps `ZMod n → ZMod 2`. -/
abbrev PolyRing (n : ℕ) := ZMod n → ZMod 2

/-- Support of a cyclic ring element. -/
def polySupp {n : ℕ} [NeZero n] (x : PolyRing n) : Finset (ZMod n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

/-- Hamming weight of a cyclic ring element. -/
def polyWeight {n : ℕ} [NeZero n] (x : PolyRing n) : ℕ :=
  (polySupp x).card

/-- Cyclic convolution multiplication `(a * b) i = ∑ j : ZMod n, a j * b (i - j)` over `ZMod 2`. -/
def cyclicConv {n : ℕ} [NeZero n] (a b : PolyRing n) : PolyRing n :=
  fun i => ∑ j : ZMod n, a j * b (i - j)

/-- Exact raw cyclic ring `pi-HQC` decryption error `e' = x * r2 + y * r1 + e`. -/
def piHqcRingError {n : ℕ} [NeZero n] (x y r1 r2 e : PolyRing n) : PolyRing n :=
  cyclicConv x r2 + cyclicConv y r1 + e

lemma cyclicConv_comm {n : ℕ} [NeZero n] (a b : PolyRing n) :
    cyclicConv a b = cyclicConv b a := by
  funext i
  unfold cyclicConv
  refine Equiv.sum_comp (Equiv.subLeft i) (fun j => a j * b (i - j)) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Equiv.subLeft_apply, mul_comm]

lemma cyclicConv_add_left {n : ℕ} [NeZero n] (a b c : PolyRing n) :
    cyclicConv (a + b) c = cyclicConv a c + cyclicConv b c := by
  funext i
  simp only [cyclicConv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma cyclicConv_add_right {n : ℕ} [NeZero n] (a b c : PolyRing n) :
    cyclicConv a (b + c) = cyclicConv a b + cyclicConv a c := by
  funext i
  simp only [cyclicConv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma cyclicConv_assoc {n : ℕ} [NeZero n] (a b c : PolyRing n) :
    cyclicConv (cyclicConv a b) c = cyclicConv a (cyclicConv b c) := by
  funext i
  unfold cyclicConv
  calc
    ∑ k : ZMod n, (∑ j : ZMod n, a j * b (k - j)) * c (i - k)
        = ∑ k : ZMod n, ∑ j : ZMod n, a j * (b (k - j) * c (i - k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ j : ZMod n, ∑ k : ZMod n, a j * (b (k - j) * c (i - k)) := Finset.sum_comm
    _ = ∑ j : ZMod n, a j * ∑ k : ZMod n, b (k - j) * c (i - k) := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ j : ZMod n, a j * ∑ k' : ZMod n, b k' * c (i - j - k') := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine (Equiv.sum_comp (Equiv.addRight j)
            (fun k => b (k - j) * c (i - k))).symm.trans ?_
          refine Finset.sum_congr rfl fun k' _ => ?_
          change b (k' + j - j) * c (i - (k' + j)) = b k' * c (i - j - k')
          rw [add_sub_cancel_right]
          congr 2
          ring

lemma polyRing_add_self {n : ℕ} (a : PolyRing n) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    a i + a i = (2 : ZMod 2) * a i := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- **Exact `pi-HQC` KEM Decapsulation Algebraic Identity:**
For every `h, x, y, r1, r2, e` in `F_2[X] / (X^n - 1)`, with public key `s = x + h * y`
and ciphertext component `u = r1 + h * r2`, decapsulation cancels `h * y * r2` identically:
`s * r2 + e + u * y = x * r2 + y * r1 + e = piHqcRingError x y r1 r2 e`. -/
theorem piHqc_decaps_error_cancel {n : ℕ} [NeZero n] (h x y r1 r2 e : PolyRing n) :
    let s := x + cyclicConv h y
    let u := r1 + cyclicConv h r2
    cyclicConv s r2 + e + cyclicConv u y = piHqcRingError x y r1 r2 e := by
  dsimp only
  unfold piHqcRingError
  rw [cyclicConv_add_left x (cyclicConv h y) r2,
      cyclicConv_add_left r1 (cyclicConv h r2) y,
      cyclicConv_comm r1 y]
  have hcancel : cyclicConv (cyclicConv h y) r2 = cyclicConv (cyclicConv h r2) y := by
    rw [cyclicConv_assoc, cyclicConv_comm y r2, ← cyclicConv_assoc]
  rw [hcancel]
  set T : PolyRing n := cyclicConv (cyclicConv h r2) y
  calc
    cyclicConv x r2 + T + e + (cyclicConv y r1 + T)
        = (cyclicConv x r2 + cyclicConv y r1 + e) + (T + T) := by ring
    _ = cyclicConv x r2 + cyclicConv y r1 + e := by rw [polyRing_add_self T, add_zero]

lemma polySupp_add_subset {n : ℕ} [NeZero n] (u v : PolyRing n) :
    polySupp (u + v) ⊆ polySupp u ∪ polySupp v := by
  intro i hi
  simp only [polySupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
  simp only [Finset.mem_union, polySupp, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, add_zero])

/-- Subadditivity of Hamming weight on `F_2[X] / (X^n - 1)`. -/
theorem hammingWeight_add_le {n : ℕ} [NeZero n] (u v : PolyRing n) :
    polyWeight (u + v) ≤ polyWeight u + polyWeight v := by
  unfold polyWeight
  calc
    (polySupp (u + v)).card ≤ (polySupp u ∪ polySupp v).card :=
      Finset.card_le_card (polySupp_add_subset u v)
    _ ≤ (polySupp u).card + (polySupp v).card := Finset.card_union_le _ _

lemma polySupp_conv_subset {n : ℕ} [NeZero n] (a b : PolyRing n) :
    polySupp (cyclicConv a b) ⊆ (polySupp a ×ˢ polySupp b).image (fun p => p.1 + p.2) := by
  intro i hi
  have hi' : (∑ j : ZMod n, a j * b (i - j)) ≠ 0 := (Finset.mem_filter.mp hi).2
  have hex : ∃ j ∈ (Finset.univ : Finset (ZMod n)), a j * b (i - j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi' (Finset.sum_eq_zero h)
  obtain ⟨j, _, hj⟩ := hex
  have ha : a j ≠ 0 := left_ne_zero_of_mul hj
  have hb : b (i - j) ≠ 0 := right_ne_zero_of_mul hj
  refine Finset.mem_image.mpr ⟨(j, i - j), ?_, by ring⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩

/-- Submultiplicativity of Hamming weight under cyclic convolution on `F_2[X] / (X^n - 1)`. -/
theorem hammingWeight_conv_le {n : ℕ} [NeZero n] (a b : PolyRing n) :
    polyWeight (cyclicConv a b) ≤ polyWeight a * polyWeight b := by
  unfold polyWeight
  calc
    (polySupp (cyclicConv a b)).card
        ≤ ((polySupp a ×ˢ polySupp b).image (fun p => p.1 + p.2)).card :=
          Finset.card_le_card (polySupp_conv_subset a b)
    _ ≤ (polySupp a ×ˢ polySupp b).card := Finset.card_image_le
    _ = (polySupp a).card * (polySupp b).card := Finset.card_product _ _

/-- **Deterministic Raw-Cyclic Weight Bound (Zero Weak Keys):**
For every `x, y, r1, r2, e` in `F_2[X] / (X^n - 1)` with weight bounds `(w, wr, we)`,
the error vector `x * r2 + y * r1 + e` has Hamming weight at most `2 * w * wr + we`. -/
theorem piHqc_error_weight_le {n w wr we : ℕ} [NeZero n]
    (x y r1 r2 e : PolyRing n)
    (hx : polyWeight x ≤ w) (hy : polyWeight y ≤ w)
    (hr1 : polyWeight r1 ≤ wr) (hr2 : polyWeight r2 ≤ wr)
    (he : polyWeight e ≤ we) :
    polyWeight (piHqcRingError x y r1 r2 e) ≤ 2 * w * wr + we := by
  unfold piHqcRingError
  have h1 : polyWeight (cyclicConv x r2) ≤ w * wr :=
    (hammingWeight_conv_le x r2).trans (Nat.mul_le_mul hx hr2)
  have h2 : polyWeight (cyclicConv y r1) ≤ w * wr :=
    (hammingWeight_conv_le y r1).trans (Nat.mul_le_mul hy hr1)
  have h3 : polyWeight (cyclicConv x r2 + cyclicConv y r1) ≤ w * wr + w * wr :=
    (hammingWeight_add_le _ _).trans (Nat.add_le_add h1 h2)
  have h4 : polyWeight (cyclicConv x r2 + cyclicConv y r1 + e) ≤ (w * wr + w * wr) + we :=
    (hammingWeight_add_le _ _).trans (Nat.add_le_add h3 he)
  have h5 : (w * wr + w * wr) + we = 2 * w * wr + we := by ring
  exact h5 ▸ h4

/-- Concrete non-vacuity witness: on `ZMod 7`, monomials achieving the sharp bound
`polyWeight (piHqcRingError x y r1 r2 e) = 2 * 1 * 1 + 1 = 3`. -/
private example :
    let x : PolyRing 7 := fun i => if i = 0 then 1 else 0
    let y : PolyRing 7 := fun i => if i = 1 then 1 else 0
    let r1 : PolyRing 7 := fun i => if i = 1 then 1 else 0
    let r2 : PolyRing 7 := fun i => if i = 0 then 1 else 0
    let e : PolyRing 7 := fun i => if i = 4 then 1 else 0
    polyWeight x ≤ 1 ∧ polyWeight y ≤ 1 ∧ polyWeight r1 ≤ 1 ∧ polyWeight r2 ≤ 1 ∧
      polyWeight e ≤ 1 ∧ polyWeight (piHqcRingError x y r1 r2 e) = 3 ∧
      polyWeight (piHqcRingError x y r1 r2 e) ≤ 2 * 1 * 1 + 1 := by
  dsimp only
  have hx : polyWeight (fun i : ZMod 7 => if i = 0 then (1 : ZMod 2) else 0) ≤ 1 := by decide
  have hy : polyWeight (fun i : ZMod 7 => if i = 1 then (1 : ZMod 2) else 0) ≤ 1 := by decide
  have he : polyWeight (fun i : ZMod 7 => if i = 4 then (1 : ZMod 2) else 0) ≤ 1 := by decide
  refine ⟨hx, hy, hy, hx, he, by decide, piHqc_error_weight_le _ _ _ _ _ hx hy hy hx he⟩

end PiHqc
