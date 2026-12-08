module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PiHqc.LinearCodeMonotone

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PiHqc.HypergeomCert: Pure-Kernel Fast Hypergeometric Tail & Dyadic DFR Certifier

Provides a 100% pure-kernel (standard axioms only) exact rational
certifier for `hypergeomTailProb n W d t` and the outer `pi-HQC` DFR bound:

1. **Balanced Binary-Splitting Range Product (`rangeProdAux`):**
   Structural-recursion binary-splitting product computing `∏_{i=0}^{len-1} (lo + i)` in
   `O(log len)` depth without `WellFounded.fix`, proving exact equality with
   `Nat.descFactorial`, `Nat.factorial`, and fast `Nat.choose` verification (`choose_eq_of_rangeProdAux`).
2. **Hypergeometric Symmetry & Falling-Factorial Identity (`hypergeomTerm_eq_descFactorial`):**
   Proves `C(d, k) * C(n - d, W - k) / C(n, W) = (d.descFactorial k * W.descFactorial k * (n - W).descFactorial (d - k)) / (k! * n.descFactorial d)`,
   completely eliminating slow recursive evaluation of `Nat.choose n W`.
3. **Exact Ratio Recurrence & Geometric Tail Bound (`hypergeomTailProb_le_geometric`):**
   For `t` above the hypergeometric mode (`(W - t) * (d - t) < (t + 1) * (n - d - W + t + 1)`),
   proves `hypergeomTerm n W d (k + 1) ≤ r_t * hypergeomTerm n W d k` for all `k ≥ t`, yielding
   `hypergeomTailProb n W d t ≤ hypergeomTerm n W d t / (1 - r_t)`.
4. **Two-Step Pure-Kernel Dyadic DFR Certification (`cert_p_blk_dyadic`, `cert_outer_dfr_lt`):**
   Reduces `254 * hypergeomTailProb n W d t ≤ A / 2^B` and
   `C(n1, s) * (min 1 (254 * hypergeomTailProb n W d t)) ^ s < 1 / 2 ^ lam`
   to two fast GMP `ℕ` inequalities checked in milliseconds by pure kernel reduction.
-/

@[expose] public section

namespace PiHqc

open scoped BigOperators

/-! ### Part 1: Balanced Binary-Splitting Range Product (`rangeProdAux`) -/

/-- Structural-recursion binary-splitting product computing `∏_{i=0}^{len-1} (lo + i)`.
Balanced splitting keeps GMP multiplications fast and pure-kernel reducible. -/
def rangeProdAux : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 1 else lo
  | depth + 1, lo, len =>
    if len = 0 then 1
    else if len = 1 then lo
    else
      let half := len / 2
      rangeProdAux depth lo half * rangeProdAux depth (lo + half) (len - half)

theorem rangeProdAux_eq :
    ∀ (depth lo len : ℕ), len ≤ 2 ^ depth →
      rangeProdAux depth lo len = ∏ i ∈ Finset.range len, (lo + i)
  | 0, lo, len, hlen => by
    unfold rangeProdAux
    by_cases h0 : len = 0
    · subst h0; simp
    · have h1 : len = 1 := by omega
      subst h1; simp [h0]
  | depth + 1, lo, len, hlen => by
    unfold rangeProdAux
    by_cases h0 : len = 0
    · subst h0; simp
    · rw [ite_eq_right h0]
      by_cases h1 : len = 1
      · subst h1; simp
      · rw [ite_eq_right h1]
        dsimp only
        have hpow : 2 ^ (depth + 1) = 2 * 2 ^ depth := by ring
        have hhalf : len / 2 ≤ 2 ^ depth := by omega
        have hrem : len - len / 2 ≤ 2 ^ depth := by omega
        rw [rangeProdAux_eq depth lo (len / 2) hhalf,
            rangeProdAux_eq depth (lo + len / 2) (len - len / 2) hrem]
        have hsplit : len = len / 2 + (len - len / 2) := by omega
        conv_rhs => rw [hsplit, Finset.prod_range_add]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by omega

theorem prod_range_eq_descFactorial (N : ℕ) :
    ∀ (K : ℕ), K ≤ N → ∏ i ∈ Finset.range K, (N + 1 - K + i) = N.descFactorial K
  | 0, _ => by simp
  | K + 1, hK => by
    rw [Finset.prod_range_succ', Nat.descFactorial_succ]
    have hshift : ∏ i ∈ Finset.range K, (N + 1 - (K + 1) + (i + 1)) =
        ∏ i ∈ Finset.range K, (N + 1 - K + i) := by
      refine Finset.prod_congr rfl fun i _ => by omega
    rw [hshift, prod_range_eq_descFactorial N K (by omega)]
    have hfirst : N + 1 - (K + 1) + 0 = N - K := by omega
    rw [hfirst, mul_comm]

theorem rangeProdAux_eq_descFactorial {depth N K : ℕ} (hK : K ≤ N) (hd : K ≤ 2 ^ depth) :
    rangeProdAux depth (N + 1 - K) K = N.descFactorial K := by
  rw [rangeProdAux_eq depth (N + 1 - K) K hd, prod_range_eq_descFactorial N K hK]

theorem rangeProdAux_eq_factorial {depth K : ℕ} (hd : K ≤ 2 ^ depth) :
    rangeProdAux depth 1 K = K.factorial := by
  have h1 : K + 1 - K = 1 := by omega
  have h := rangeProdAux_eq_descFactorial (depth := depth) (N := K) (K := K) le_rfl hd
  rw [h1, Nat.descFactorial_self] at h
  exact h

/-- Fast pure-kernel `Nat.choose` certifier avoiding Pascal recursion:
verifies `N.choose K = C` from `C * K! = N.descFactorial K` via `rangeProdAux`. -/
theorem choose_eq_of_rangeProdAux {depth N K C : ℕ} (hK : K ≤ N) (hd : K ≤ 2 ^ depth)
    (hmul : C * rangeProdAux depth 1 K = rangeProdAux depth (N + 1 - K) K) :
    N.choose K = C := by
  rw [rangeProdAux_eq_factorial hd, rangeProdAux_eq_descFactorial hK hd,
      Nat.descFactorial_eq_factorial_mul_choose] at hmul
  have hcomm : N.choose K * K.factorial = C * K.factorial := by
    rw [mul_comm (N.choose K) K.factorial, ← hmul]
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos K) hcomm

/-! ### Part 2: Exact Hypergeometric Term, Symmetry & Ratio Recurrence -/

/-- Exact `k`-th hypergeometric probability term `C(d, k) * C(n - d, W - k) / C(n, W)`. -/
def hypergeomTerm (n W d k : ℕ) : ℚ :=
  (d.choose k * (n - d).choose (W - k) : ℚ) / (n.choose W : ℚ)

lemma hypergeomTailProb_eq_sum_term (n W d t : ℕ) :
    hypergeomTailProb n W d t = ∑ k ∈ Finset.Icc t (min W d), hypergeomTerm n W d k := by
  unfold hypergeomTailProb hypergeomTerm
  rw [Finset.sum_div]

lemma hypergeomTerm_nonneg (n W d k : ℕ) : 0 ≤ hypergeomTerm n W d k := by
  unfold hypergeomTerm
  positivity

private lemma descFactorial_mul_factorial_sub {a b : ℕ} (h : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm b.factorial (a.choose b)]
  exact Nat.choose_mul_factorial_mul_factorial h

/-- **Exact Hypergeometric Symmetry + Falling-Factorial Identity:**
Rewrites `C(d, k) * C(n - d, W - k) / C(n, W)` directly in terms of falling factorials of
length `≤ d`, eliminating `C(n, W)` completely. -/
theorem hypergeomTerm_eq_descFactorial {n W d k : ℕ}
    (hd : d ≤ n) (hW : W ≤ n) (hkd : k ≤ d) (hkW : k ≤ W) (hdk : d - k ≤ n - W) :
    hypergeomTerm n W d k =
      ((d.descFactorial k * W.descFactorial k * (n - W).descFactorial (d - k) : ℕ) : ℚ) /
        ((k.factorial * n.descFactorial d : ℕ) : ℚ) := by
  have hWk_le : W - k ≤ n - d := by omega
  have hrem_eq : n - d - (W - k) = n - W - (d - k) := by omega
  set m_rem : ℕ := n - W - (d - k)
  let M : ℕ := (d - k).factorial * (W - k).factorial * m_rem.factorial * (n - d).factorial
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have h1 : d.choose k * k.factorial * (d - k).factorial = d.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkd
  have h2 : (n - d).choose (W - k) * (W - k).factorial * m_rem.factorial = (n - d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial hWk_le
    rwa [hrem_eq] at h
  have h3 : n.descFactorial d * (n - d).factorial = n.factorial :=
    descFactorial_mul_factorial_sub hd
  have h4 : d.descFactorial k * (d - k).factorial = d.factorial :=
    descFactorial_mul_factorial_sub hkd
  have h5 : W.descFactorial k * (W - k).factorial = W.factorial :=
    descFactorial_mul_factorial_sub hkW
  have h6 : (n - W).descFactorial (d - k) * m_rem.factorial = (n - W).factorial :=
    descFactorial_mul_factorial_sub hdk
  have h7 : n.choose W * W.factorial * (n - W).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hW
  have hnat_mul :
      (d.choose k * (n - d).choose (W - k) * (k.factorial * n.descFactorial d)) * M =
      (d.descFactorial k * W.descFactorial k * (n - W).descFactorial (d - k) * n.choose W) * M := by
    calc
      (d.choose k * (n - d).choose (W - k) * (k.factorial * n.descFactorial d)) * M
          = (d.choose k * k.factorial * (d - k).factorial) *
              ((n - d).choose (W - k) * (W - k).factorial * m_rem.factorial) *
              (n.descFactorial d * (n - d).factorial) := by dsimp only [M]; ring
      _ = d.factorial * (n - d).factorial * n.factorial := by rw [h1, h2, h3]
      _ = d.factorial * (n.choose W * W.factorial * (n - W).factorial) * (n - d).factorial := by
          rw [h7]; ring
      _ = (d.descFactorial k * (d - k).factorial) *
            (n.choose W * (W.descFactorial k * (W - k).factorial) *
              ((n - W).descFactorial (d - k) * m_rem.factorial)) * (n - d).factorial := by
          rw [h4, h5, h6]
      _ = (d.descFactorial k * W.descFactorial k * (n - W).descFactorial (d - k) *
            n.choose W) * M := by dsimp only [M]; ring
  have hnat :
      d.choose k * (n - d).choose (W - k) * (k.factorial * n.descFactorial d) =
      d.descFactorial k * W.descFactorial k * (n - W).descFactorial (d - k) * n.choose W :=
    Nat.eq_of_mul_eq_mul_right hM_pos hnat_mul
  have hch_pos : (0 : ℚ) < (n.choose W : ℚ) := by
    exact_mod_cast Nat.choose_pos hW
  have hden_pos : (0 : ℚ) < ((k.factorial * n.descFactorial d : ℕ) : ℚ) := by
    have hd_pos : 0 < n.descFactorial d := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos d) (Nat.choose_pos hd)
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos k) hd_pos
  unfold hypergeomTerm
  rw [div_eq_div_iff hch_pos.ne' hden_pos.ne']
  have hq : ((d.choose k * (n - d).choose (W - k) * (k.factorial * n.descFactorial d) : ℕ) : ℚ) =
      ((d.descFactorial k * W.descFactorial k * (n - W).descFactorial (d - k) *
        n.choose W : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq ⊢
  linarith

/-- Exact consecutive hypergeometric numerator identity:
`T(k + 1) * ((k + 1) * (n - d - W + k + 1)) = T(k) * ((d - k) * (W - k))`. -/
lemma hypergeomNum_succ_mul {n W d k : ℕ} (hkW : k < W) (hWd : d + W ≤ n) :
    (d.choose (k + 1) * (n - d).choose (W - (k + 1))) * ((k + 1) * (n - d - W + k + 1)) =
      (d.choose k * (n - d).choose (W - k)) * ((d - k) * (W - k)) := by
  have h1 : d.choose (k + 1) * (k + 1) = d.choose k * (d - k) :=
    Nat.choose_succ_right_eq d k
  have hr_succ : (W - (k + 1)) + 1 = W - k := by omega
  have h2_raw : (n - d).choose ((W - (k + 1)) + 1) * ((W - (k + 1)) + 1) =
      (n - d).choose (W - (k + 1)) * ((n - d) - (W - (k + 1))) :=
    Nat.choose_succ_right_eq (n - d) (W - (k + 1))
  have hsub_eq : (n - d) - (W - (k + 1)) = n - d - W + k + 1 := by omega
  rw [hr_succ, hsub_eq] at h2_raw
  calc
    (d.choose (k + 1) * (n - d).choose (W - (k + 1))) * ((k + 1) * (n - d - W + k + 1))
        = (d.choose (k + 1) * (k + 1)) *
            ((n - d).choose (W - (k + 1)) * (n - d - W + k + 1)) := by ring
    _ = (d.choose k * (d - k)) * ((n - d).choose (W - k) * (W - k)) := by rw [h1, ← h2_raw]
    _ = (d.choose k * (n - d).choose (W - k)) * ((d - k) * (W - k)) := by ring

/-- Consecutive hypergeometric term ratio bound for `k ≥ t`:
`hypergeomTerm n W d (k + 1) ≤ r_t * hypergeomTerm n W d k`. -/
lemma hypergeomTerm_succ_le_ratio {n W d t k : ℕ}
    (htk : t ≤ k) (hkW : k < W) (hWd : d + W ≤ n) :
    hypergeomTerm n W d (k + 1) ≤
      (((W - t) * (d - t) : ℕ) : ℚ) / (((t + 1) * (n - d - W + t + 1) : ℕ) : ℚ) *
        hypergeomTerm n W d k := by
  set num_r : ℕ := (W - t) * (d - t)
  set den_r : ℕ := (t + 1) * (n - d - W + t + 1)
  have hden_pos_nat : 0 < den_r :=
    Nat.mul_pos (Nat.succ_pos t) (by omega)
  have hden_pos : (0 : ℚ) < (den_r : ℚ) := by exact_mod_cast hden_pos_nat
  have hstep_nat :
      (d.choose (k + 1) * (n - d).choose (W - (k + 1))) * den_r ≤
      (d.choose k * (n - d).choose (W - k)) * num_r := by
    have hden_le : den_r ≤ (k + 1) * (n - d - W + k + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnum_le : (d - k) * (W - k) ≤ num_r := by
      have h1 : d - k ≤ d - t := Nat.sub_le_sub_left htk d
      have h2 : W - k ≤ W - t := Nat.sub_le_sub_left htk W
      have := Nat.mul_le_mul h2 h1
      simpa [num_r, mul_comm] using this
    calc
      (d.choose (k + 1) * (n - d).choose (W - (k + 1))) * den_r
          ≤ (d.choose (k + 1) * (n - d).choose (W - (k + 1))) *
              ((k + 1) * (n - d - W + k + 1)) :=
            Nat.mul_le_mul_left _ hden_le
      _ = (d.choose k * (n - d).choose (W - k)) * ((d - k) * (W - k)) :=
            hypergeomNum_succ_mul hkW hWd
      _ ≤ (d.choose k * (n - d).choose (W - k)) * num_r :=
            Nat.mul_le_mul_left _ hnum_le
  have hstep_q :
      ((d.choose (k + 1) * (n - d).choose (W - (k + 1)) : ℕ) : ℚ) * (den_r : ℚ) ≤
      ((d.choose k * (n - d).choose (W - k) : ℕ) : ℚ) * (num_r : ℚ) := by
    exact_mod_cast hstep_nat
  unfold hypergeomTerm
  have hmul_div :
      (num_r : ℚ) / (den_r : ℚ) *
        ((d.choose k * (n - d).choose (W - k) : ℚ) / (n.choose W : ℚ)) =
      (((d.choose k * (n - d).choose (W - k) : ℚ) * (num_r : ℚ)) / (den_r : ℚ)) /
        (n.choose W : ℚ) := by
    ring
  rw [hmul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ hden_pos]
  push_cast at hstep_q
  exact hstep_q

/-! ### Part 3: Geometric Tail Bound & Two-Step Pure-Kernel Dyadic Certifiers -/

/-- **Geometric Tail Bound for `hypergeomTailProb`:**
When `(W - t) * (d - t) < (t + 1) * (n - d - W + t + 1)`, the entire hypergeometric tail
`∑_{k=t}^{min(W, d)} H(k)` is bounded by `H(t) * den_r / (den_r - num_r)` expressed purely
via falling factorials of length `≤ d`. -/
theorem hypergeomTailProb_le_geometric {n W d t : ℕ}
    (hWd : d + W ≤ n) (htd : t ≤ d) (htW : t ≤ W)
    (hden_gt : (W - t) * (d - t) < (t + 1) * (n - d - W + t + 1)) :
    hypergeomTailProb n W d t ≤
      ((((t + 1) * (n - d - W + t + 1)) * d.descFactorial t * W.descFactorial t *
          (n - W).descFactorial (d - t) : ℕ) : ℚ) /
        (((((t + 1) * (n - d - W + t + 1)) - (W - t) * (d - t)) * t.factorial *
          n.descFactorial d : ℕ) : ℚ) := by
  have hd : d ≤ n := by omega
  have hW : W ≤ n := by omega
  have hdt : d - t ≤ n - W := by omega
  set num_r : ℕ := (W - t) * (d - t)
  set den_r : ℕ := (t + 1) * (n - d - W + t + 1)
  set r : ℚ := (num_r : ℚ) / (den_r : ℚ)
  have hden_pos_nat : 0 < den_r := by omega
  have hden_pos : (0 : ℚ) < (den_r : ℚ) := by exact_mod_cast hden_pos_nat
  have hr_nonneg : 0 ≤ r := by dsimp only [r]; positivity
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [div_lt_one hden_pos]
    exact_mod_cast hden_gt
  have hterm_pow : ∀ j : ℕ, t + j ≤ min W d →
      hypergeomTerm n W d (t + j) ≤ r ^ j * hypergeomTerm n W d t := by
    intro j
    induction j with
    | zero =>
      intro _; simp
    | succ j ih =>
      intro hle
      have htj_ltW : t + j < W := by omega
      have hstep := hypergeomTerm_succ_le_ratio (n := n) (W := W) (d := d) (t := t) (k := t + j)
        (by omega) htj_ltW hWd
      have hih := ih (by omega)
      calc
        hypergeomTerm n W d (t + (j + 1))
            = hypergeomTerm n W d ((t + j) + 1) := by ring_nf
        _ ≤ r * hypergeomTerm n W d (t + j) := hstep
        _ ≤ r * (r ^ j * hypergeomTerm n W d t) := mul_le_mul_of_nonneg_left hih hr_nonneg
        _ = r ^ (j + 1) * hypergeomTerm n W d t := by rw [pow_succ', mul_assoc]
  have hsum_reindex :
      hypergeomTailProb n W d t =
        ∑ j ∈ Finset.range (min W d - t + 1), hypergeomTerm n W d (t + j) := by
    rw [hypergeomTailProb_eq_sum_term]
    symm
    refine Finset.sum_bij (fun j _ => t + j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt : j < min W d - t + 1 := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hgeom_sum_le :
      ∑ j ∈ Finset.range (min W d - t + 1), r ^ j ≤ 1 / (1 - r) := by
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    rw [le_div_iff₀ h1r_pos]
    have hmul : (∑ j ∈ Finset.range (min W d - t + 1), r ^ j) * (1 - r) =
        1 - r ^ (min W d - t + 1) := by
      have hgeom_id : ∀ L : ℕ, (∑ j ∈ Finset.range L, r ^ j) * (1 - r) = 1 - r ^ L := by
        intro L
        induction L with
        | zero => simp
        | succ L ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
          ring
      exact hgeom_id _
    rw [hmul]
    have hrpow_nonneg : 0 ≤ r ^ (min W d - t + 1) := pow_nonneg hr_nonneg _
    linarith
  have htail_le :
      hypergeomTailProb n W d t ≤ (1 / (1 - r)) * hypergeomTerm n W d t := by
    rw [hsum_reindex]
    calc
      ∑ j ∈ Finset.range (min W d - t + 1), hypergeomTerm n W d (t + j)
          ≤ ∑ j ∈ Finset.range (min W d - t + 1), (r ^ j * hypergeomTerm n W d t) := by
            refine Finset.sum_le_sum fun j hj => hterm_pow j ?_
            have hjlt : j < min W d - t + 1 := Finset.mem_range.mp hj
            omega
      _ = (∑ j ∈ Finset.range (min W d - t + 1), r ^ j) * hypergeomTerm n W d t :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - r)) * hypergeomTerm n W d t :=
            mul_le_mul_of_nonneg_right hgeom_sum_le (hypergeomTerm_nonneg n W d t)
  have h1r_eq : 1 / (1 - r) = (den_r : ℚ) / ((den_r - num_r : ℕ) : ℚ) := by
    have hsub_pos : (0 : ℚ) < ((den_r - num_r : ℕ) : ℚ) := by
      exact_mod_cast Nat.sub_pos_of_lt hden_gt
    have hcast_sub : ((den_r - num_r : ℕ) : ℚ) = (den_r : ℚ) - (num_r : ℚ) :=
      Nat.cast_sub hden_gt.le
    dsimp only [r]
    rw [hcast_sub]
    field_simp [hden_pos.ne', hsub_pos.ne']
  rw [h1r_eq, hypergeomTerm_eq_descFactorial hd hW htd htW hdt] at htail_le
  refine htail_le.trans_eq ?_
  push_cast
  ring

/-- **Step 1 Pure-Kernel Dyadic Block-Failure Certifier:**
Proves `254 * hypergeomTailProb n W d t ≤ A / 2 ^ B` from ONE single pure-`ℕ` inequality
using balanced binary-splitting `rangeProdAux`. -/
theorem cert_p_blk_dyadic {n W d t A B depth : ℕ}
    (hWd : d + W ≤ n) (htd : t ≤ d) (htW : t ≤ W)
    (hdepth : d ≤ 2 ^ depth)
    (hden_gt : (W - t) * (d - t) < (t + 1) * (n - d - W + t + 1))
    (hcert :
      254 * 2 ^ B * ((t + 1) * (n - d - W + t + 1)) *
          rangeProdAux depth (d + 1 - t) t *
          rangeProdAux depth (W + 1 - t) t *
          rangeProdAux depth (n - W + 1 - (d - t)) (d - t) ≤
        A * (((t + 1) * (n - d - W + t + 1)) - (W - t) * (d - t)) *
          rangeProdAux depth 1 t *
          rangeProdAux depth (n + 1 - d) d) :
    254 * hypergeomTailProb n W d t ≤ (A : ℚ) / ((2 ^ B : ℕ) : ℚ) := by
  have hd : d ≤ n := by omega
  have hdt : d - t ≤ n - W := by omega
  rw [rangeProdAux_eq_descFactorial htd (htd.trans hdepth),
      rangeProdAux_eq_descFactorial htW (htd.trans hdepth),
      rangeProdAux_eq_descFactorial hdt ((Nat.sub_le d t).trans hdepth),
      rangeProdAux_eq_factorial (htd.trans hdepth),
      rangeProdAux_eq_descFactorial hd hdepth] at hcert
  have hgeom := hypergeomTailProb_le_geometric hWd htd htW hden_gt
  have hstep : 254 * hypergeomTailProb n W d t ≤
      ((254 * ((t + 1) * (n - d - W + t + 1)) * d.descFactorial t * W.descFactorial t *
          (n - W).descFactorial (d - t) : ℕ) : ℚ) /
        (((((t + 1) * (n - d - W + t + 1)) - (W - t) * (d - t)) * t.factorial *
          n.descFactorial d : ℕ) : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℚ) ≤ 254)
    refine hmul.trans_eq ?_
    push_cast
    ring
  refine hstep.trans ?_
  have hden1_pos : (0 : ℚ) <
      (((((t + 1) * (n - d - W + t + 1)) - (W - t) * (d - t)) * t.factorial *
        n.descFactorial d : ℕ) : ℚ) := by
    have hnd_pos : 0 < n.descFactorial d := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos d) (Nat.choose_pos hd)
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hden_gt) (Nat.factorial_pos t))
      hnd_pos
  have hden2_pos : (0 : ℚ) < ((2 ^ B : ℕ) : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by positivity : 2 ^ B ≠ 0)
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  have hcert_q :
      ((254 * 2 ^ B * ((t + 1) * (n - d - W + t + 1)) * d.descFactorial t * W.descFactorial t *
          (n - W).descFactorial (d - t) : ℕ) : ℚ) ≤
      ((A * (((t + 1) * (n - d - W + t + 1)) - (W - t) * (d - t)) * t.factorial *
          n.descFactorial d : ℕ) : ℚ) := by
    exact_mod_cast hcert
  push_cast at hcert_q ⊢
  linarith

/-- **Step 2 Pure-Kernel Outer DFR Certifier:**
Combines `254 * hypergeomTailProb n W d t ≤ A / 2 ^ B`, `n1.choose s = C`, and the low-bit-width
integer inequality `C * A ^ s < 2 ^ (B * s - lam)` to prove:
`(n1.choose s : ℚ) * (min 1 (254 * hypergeomTailProb n W d t)) ^ s < 1 / 2 ^ lam`. -/
theorem cert_outer_dfr_lt {n W d t n1 s A B C lam : ℕ}
    (hp : 254 * hypergeomTailProb n W d t ≤ (A : ℚ) / ((2 ^ B : ℕ) : ℚ))
    (hC : n1.choose s = C)
    (hlam : lam ≤ B * s)
    (hfinal : C * A ^ s < 2 ^ (B * s - lam)) :
    (n1.choose s : ℚ) * (min 1 (254 * hypergeomTailProb n W d t)) ^ s <
      (1 : ℚ) / (2 ^ lam : ℚ) := by
  have hmin_nonneg : 0 ≤ min (1 : ℚ) (254 * hypergeomTailProb n W d t) :=
    le_min (by positivity) (mul_nonneg (by positivity) (hypergeomTailProb_nonneg n W d t))
  have hmin_le : min (1 : ℚ) (254 * hypergeomTailProb n W d t) ≤ (A : ℚ) / ((2 ^ B : ℕ) : ℚ) :=
    (min_le_right _ _).trans hp
  have hpow_le : (min (1 : ℚ) (254 * hypergeomTailProb n W d t)) ^ s ≤
      ((A : ℚ) / ((2 ^ B : ℕ) : ℚ)) ^ s :=
    pow_le_pow_left₀ hmin_nonneg hmin_le s
  have hlhs_le :
      (n1.choose s : ℚ) * (min 1 (254 * hypergeomTailProb n W d t)) ^ s ≤
      ((C * A ^ s : ℕ) : ℚ) / ((2 ^ (B * s) : ℕ) : ℚ) := by
    rw [hC]
    calc
      (C : ℚ) * (min 1 (254 * hypergeomTailProb n W d t)) ^ s
          ≤ (C : ℚ) * ((A : ℚ) / ((2 ^ B : ℕ) : ℚ)) ^ s :=
            mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg C)
      _ = ((C * A ^ s : ℕ) : ℚ) / ((2 ^ (B * s) : ℕ) : ℚ) := by
            rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.cast_mul, Nat.cast_pow,
                Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
  refine hlhs_le.trans_lt ?_
  have hden_pos : (0 : ℚ) < ((2 ^ (B * s) : ℕ) : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by positivity : 2 ^ (B * s) ≠ 0)
  have hlam_pos : (0 : ℚ) < (2 ^ lam : ℚ) := by positivity
  rw [div_lt_div_iff₀ hden_pos hlam_pos, one_mul]
  have hpow_split : 2 ^ (B * s - lam) * 2 ^ lam = 2 ^ (B * s) := by
    rw [← pow_add, Nat.sub_add_cancel hlam]
  have hlt_nat : (C * A ^ s) * 2 ^ lam < 2 ^ (B * s) := by
    calc
      (C * A ^ s) * 2 ^ lam < 2 ^ (B * s - lam) * 2 ^ lam :=
        Nat.mul_lt_mul_of_pos_right hfinal (Nat.pos_of_ne_zero (by positivity : 2 ^ lam ≠ 0))
      _ = 2 ^ (B * s) := hpow_split
  have hlt_q : (((C * A ^ s) * 2 ^ lam : ℕ) : ℚ) < ((2 ^ (B * s) : ℕ) : ℚ) := by
    exact_mod_cast hlt_nat
  push_cast at hlt_q ⊢
  exact hlt_q

end PiHqc
