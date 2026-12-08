module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PiHqc.PrattPrimality: Pure-Kernel Lucas/Pratt Primality, Primitive-Root-2, and GF(2) Cyclotomic Irreducibility

Provides a 100% pure-kernel (standard axioms only) Lucas/Pratt
primality and primitive-root-2 certifier, certifying all three canonical `pi-HQC` ring moduli:
- `pi-HQC-128`: `n = 26947` (`26946 = 2 * 3^3 * 499`), `Nat.Prime 26947 ∧ orderOf (2 : ZMod 26947) = 26946`
- `pi-HQC-192`: `n = 59083` (`59082 = 2 * 3 * 43 * 229`), `Nat.Prime 59083 ∧ orderOf (2 : ZMod 59083) = 59082`
- `pi-HQC-256`: `n = 98869` (`98868 = 2^2 * 3 * 7 * 11 * 107`), `Nat.Prime 98869 ∧ orderOf (2 : ZMod 98869) = 98868`

Also proves the general algebraic theorem `cyclotomic_irreducible_zmod2_of_orderOf_two`:
for every odd prime `p` with `orderOf (2 : ZMod p) = p - 1`, the cyclotomic polynomial
`Φ_p(X) = 1 + X + ... + X^(p - 1)` is irreducible over `ZMod 2`, so `X^p - 1 = (X - 1) * Φ_p(X)`
has no nontrivial subfield factors.
-/

@[expose] public section

namespace PiHqc

open scoped BigOperators Polynomial

/-! ### Part 1: Fast Structural Binary Modular Exponentiation (`powModAux`) -/

/-- Structural-recursion binary modular exponentiation `a ^ e % m` (kernel-reducible in O(log e)). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

theorem powModAux_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModAux fuel a e m = a ^ e % m
  | 0, a, e, m, hlt => by
    have he : e = 0 := by omega
    subst he
    simp [powModAux]
  | fuel + 1, a, e, m, hlt => by
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · rw [ite_eq_right he]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih : powModAux fuel a (e / 2) m = a ^ (e / 2) % m :=
        powModAux_eq fuel a (e / 2) m hhalf_lt
      dsimp only
      rw [ih]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hmod : e % 2 = 0
      · rw [ite_eq_left hmod]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]
      · rw [ite_eq_right hmod]
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [Nat.mod_mul_mod, ← pow_succ, heq]

private lemma zmod_pow_eq_one_of_powModAux {p a e fuel : ℕ}
    (he : e < 2 ^ fuel) (h : powModAux fuel a e p = 1) :
    (a : ZMod p) ^ e = 1 := by
  have hmod : a ^ e % p = 1 := (powModAux_eq fuel a e p he).symm.trans h
  calc
    (a : ZMod p) ^ e = ((a ^ e : ℕ) : ZMod p) := by push_cast; rfl
    _ = ((a ^ e % p : ℕ) : ZMod p) := (ZMod.natCast_mod (a ^ e) p).symm
    _ = ((1 : ℕ) : ZMod p) := by rw [hmod]
    _ = 1 := Nat.cast_one

private lemma zmod_pow_ne_one_of_powModAux {p a e fuel : ℕ}
    (hp1 : 1 < p) (he : e < 2 ^ fuel) (h : powModAux fuel a e p ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  intro heq
  have : NeZero p := ⟨by omega⟩
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa using heq
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp1] at hval
  exact h ((powModAux_eq fuel a e p he).trans hval)

/-! ### Part 2: General Pure-Kernel Lucas / Pratt Primality & Primitive-Root Verifier -/

private lemma prime_dvd_factor_list {q : ℕ} (hq : Nat.Prime q) :
    ∀ (facs : List (ℕ × ℕ)),
      (∀ x ∈ facs, Nat.Prime x.1) →
      q ∣ (facs.map (fun x => x.1 ^ x.2)).prod →
      ∃ x ∈ facs, q = x.1
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hq.two_le; omega)
  | x :: xs, hprimes, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hxprime : Nat.Prime x.1 := hprimes x (List.mem_cons_self ..)
      have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      rcases (Nat.dvd_prime hxprime).mp hqx with hq1 | rfl
      · exact absurd hq1 hq.ne_one
      · exact ⟨x, List.mem_cons_self .., rfl⟩
    · obtain ⟨y, hy, rfl⟩ := prime_dvd_factor_list hq xs
        (fun z hz => hprimes z (List.mem_cons_of_mem _ hz)) h2
      exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

/-- **Pure-Kernel Lucas/Pratt Primality & Primitive-Root Theorem:**
Given a complete prime factorization `facs` of `p - 1` and a witness `a` verified by
`powModAux`, simultaneously proves `Nat.Prime p` AND `orderOf (a : ZMod p) = p - 1`. -/
theorem lucas_prime_and_orderOf {p a fuel : ℕ} (facs : List (ℕ × ℕ))
    (hp1 : 1 < p) (hfuel : p - 1 < 2 ^ fuel)
    (hprod : (facs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprimes : ∀ x ∈ facs, Nat.Prime x.1)
    (hfermat : powModAux fuel a (p - 1) p = 1)
    (hchecks : ∀ x ∈ facs, powModAux fuel a ((p - 1) / x.1) p ≠ 1) :
    Nat.Prime p ∧ orderOf (a : ZMod p) = p - 1 := by
  have ha : (a : ZMod p) ^ (p - 1) = 1 := zmod_pow_eq_one_of_powModAux hfuel hfermat
  have hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
    intro q hq hqdvd
    obtain ⟨x, hx, rfl⟩ := prime_dvd_factor_list hq facs hprimes (hprod.symm ▸ hqdvd)
    have hlt : (p - 1) / x.1 < 2 ^ fuel := (Nat.div_le_self (p - 1) x.1).trans_lt hfuel
    exact zmod_pow_ne_one_of_powModAux hp1 hlt (hchecks x hx)
  refine ⟨lucas_primality p (a : ZMod p) ha hd, ?_⟩
  exact orderOf_eq_of_pow_and_pow_div_prime ha hd

/-! ### Part 3: Recursive Pratt Primality Certificates for All Auxiliary Prime Factors -/

private theorem prime_3 : Nat.Prime 3 := by
  refine (lucas_prime_and_orderOf (p := 3) (a := 2) (fuel := 2) [(2, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact Nat.prime_two

private theorem prime_5 : Nat.Prime 5 := by
  refine (lucas_prime_and_orderOf (p := 5) (a := 2) (fuel := 3) [(2, 2)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact Nat.prime_two

private theorem prime_7 : Nat.Prime 7 := by
  refine (lucas_prime_and_orderOf (p := 7) (a := 3) (fuel := 3) [(2, 1), (3, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_3

private theorem prime_11 : Nat.Prime 11 := by
  refine (lucas_prime_and_orderOf (p := 11) (a := 2) (fuel := 4) [(2, 1), (5, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_5

private theorem prime_13 : Nat.Prime 13 := by
  refine (lucas_prime_and_orderOf (p := 13) (a := 2) (fuel := 4) [(2, 2), (3, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_3

private theorem prime_19 : Nat.Prime 19 := by
  refine (lucas_prime_and_orderOf (p := 19) (a := 2) (fuel := 5) [(2, 1), (3, 2)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_3

private theorem prime_41 : Nat.Prime 41 := by
  refine (lucas_prime_and_orderOf (p := 41) (a := 6) (fuel := 6) [(2, 3), (5, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_5

private theorem prime_43 : Nat.Prime 43 := by
  refine (lucas_prime_and_orderOf (p := 43) (a := 3) (fuel := 6) [(2, 1), (3, 1), (7, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact prime_3
  · exact prime_7

private theorem prime_53 : Nat.Prime 53 := by
  refine (lucas_prime_and_orderOf (p := 53) (a := 2) (fuel := 6) [(2, 2), (13, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_13

private theorem prime_83 : Nat.Prime 83 := by
  refine (lucas_prime_and_orderOf (p := 83) (a := 2) (fuel := 7) [(2, 1), (41, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_41

private theorem prime_107 : Nat.Prime 107 := by
  refine (lucas_prime_and_orderOf (p := 107) (a := 2) (fuel := 7) [(2, 1), (53, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Nat.prime_two
  · exact prime_53

private theorem prime_229 : Nat.Prime 229 := by
  refine (lucas_prime_and_orderOf (p := 229) (a := 6) (fuel := 8) [(2, 2), (3, 1), (19, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact prime_3
  · exact prime_19

private theorem prime_499 : Nat.Prime 499 := by
  refine (lucas_prime_and_orderOf (p := 499) (a := 7) (fuel := 9) [(2, 1), (3, 1), (83, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact prime_3
  · exact prime_83

/-! ### Part 4: Certified Primality & Primitive-Root-2 Theorems for Canonical `pi-HQC` Rings -/

/-- **`pi-HQC-128` Ring Certification:** `26947` is prime and `2` is a primitive root mod `26947`
(`26946 = 2 * 3^3 * 499`). -/
theorem prime_and_orderOf_two_26947 :
    Nat.Prime 26947 ∧ orderOf (2 : ZMod 26947) = 26946 := by
  refine lucas_prime_and_orderOf (p := 26947) (a := 2) (fuel := 15) [(2, 1), (3, 3), (499, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact prime_3
  · exact prime_499

/-- **`pi-HQC-192` Ring Certification:** `59083` is prime and `2` is a primitive root mod `59083`
(`59082 = 2 * 3 * 43 * 229`). -/
theorem prime_and_orderOf_two_59083 :
    Nat.Prime 59083 ∧ orderOf (2 : ZMod 59083) = 59082 := by
  refine lucas_prime_and_orderOf (p := 59083) (a := 2) (fuel := 16)
    [(2, 1), (3, 1), (43, 1), (229, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Nat.prime_two
  · exact prime_3
  · exact prime_43
  · exact prime_229

/-- **`pi-HQC-256` Ring Certification:** `98869` is prime and `2` is a primitive root mod `98869`
(`98868 = 2^2 * 3 * 7 * 11 * 107`). -/
theorem prime_and_orderOf_two_98869 :
    Nat.Prime 98869 ∧ orderOf (2 : ZMod 98869) = 98868 := by
  refine lucas_prime_and_orderOf (p := 98869) (a := 2) (fuel := 17)
    [(2, 2), (3, 1), (7, 1), (11, 1), (107, 1)]
    (by decide) (by decide) (by decide) ?_ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Nat.prime_two
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_107

/-! ### Part 5: Algebraic Irreducibility of `Φ_p(X)` over `GF(2)` When `orderOf (2 : ZMod p) = p - 1` -/

/-- **Irreducibility of `Φ_p(X)` over `GF(2)`:**
For any odd prime `p` such that `2` is a primitive root modulo `p`, the `p`-th cyclotomic
polynomial `Φ_p(X) = 1 + X + ... + X^(p - 1)` is irreducible in `(ZMod 2)[X]`, and
`X^p - 1 = (X - 1) * Φ_p(X)`. -/
theorem cyclotomic_irreducible_zmod2_of_orderOf_two {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) (hord : orderOf (2 : ZMod p) = p - 1) :
    Irreducible (Polynomial.cyclotomic p (ZMod 2)) ∧
      (Polynomial.X ^ p - 1 : (ZMod 2)[X]) =
        (Polynomial.X - 1) * Polynomial.cyclotomic p (ZMod 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfac : (Polynomial.X ^ p - 1 : (ZMod 2)[X]) =
      (Polynomial.X - 1) * Polynomial.cyclotomic p (ZMod 2) := by
    rw [mul_comm, Polynomial.cyclotomic_prime_mul_X_sub_one (ZMod 2) p]
  refine ⟨?_, hfac⟩
  set Φ : (ZMod 2)[X] := Polynomial.cyclotomic p (ZMod 2)
  have hΦ_deg : Φ.natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hp_ge3 : 3 ≤ p := by
    rcases hodd with ⟨k, rfl⟩
    have := hp.two_le
    omega
  have hΦ_ne0 : Φ ≠ 0 := Polynomial.cyclotomic_ne_zero p (ZMod 2)
  have hΦ_notUnit : ¬ IsUnit Φ := by
    intro hu
    have h0 : Φ.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hΦ_notUnit, ?_⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha_nu, hb_nu⟩
  have ha_ne0 : a ≠ 0 := fun h => hΦ_ne0 (by rw [hab, h, zero_mul])
  have hb_ne0 : b ≠ 0 := fun h => hΦ_ne0 (by rw [hab, h, mul_zero])
  have ha_deg_pos : 1 ≤ a.natDegree := by
    by_contra h0
    have hdeg0 : a.natDegree = 0 := by omega
    exact ha_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (Polynomial.degree_eq_natDegree ha_ne0 ▸ by simp [hdeg0]))
  have hb_deg_pos : 1 ≤ b.natDegree := by
    by_contra h0
    have hdeg0 : b.natDegree = 0 := by omega
    exact hb_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (Polynomial.degree_eq_natDegree hb_ne0 ▸ by simp [hdeg0]))
  have hdeg_sum : a.natDegree + b.natDegree = p - 1 := by
    rw [← Polynomial.natDegree_mul ha_ne0 hb_ne0, ← hab, hΦ_deg]
  have ha_deg_lt : a.natDegree < p - 1 := by omega
  obtain ⟨g, hg_irr, hg_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor ha_nu ha_ne0
  have hg_dvd_Φ : g ∣ Φ := dvd_trans hg_dvd_a (hab ▸ dvd_mul_right a b)
  have hg_ne0 : g ≠ 0 := hg_irr.ne_zero
  have hg_deg_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    exact hg_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (Polynomial.degree_eq_natDegree hg_ne0 ▸ by simp [hdeg0]))
  have hg_deg_le : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_a ha_ne0
  have hg_deg_lt : g.natDegree < p - 1 := lt_of_le_of_lt hg_deg_le ha_deg_lt
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  let pb : PowerBasis (ZMod 2) K := AdjoinRoot.powerBasis hg_ne0
  have : Module.Finite (ZMod 2) K := Module.Finite.of_basis pb.basis
  have : Finite K := Module.finite_of_finite (ZMod 2) (M := K)
  let _ : Fintype K := Fintype.ofFinite K
  have hfinrank : Module.finrank (ZMod 2) K = g.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  have hcardK : Fintype.card K = 2 ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card, hfinrank]
  let α : K := AdjoinRoot.root g
  have hα_g : Polynomial.aeval α g = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hα_Φ : Polynomial.aeval α Φ = 0 := by
    rcases hg_dvd_Φ with ⟨q, hq⟩
    rw [hq, map_mul, hα_g, zero_mul]
  have hα_pow : α ^ p = 1 := by
    have h0 : Polynomial.aeval α (Polynomial.X ^ p - 1 : (ZMod 2)[X]) = 0 := by
      rw [hfac, map_mul, hα_Φ, mul_zero]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have hα_ne1 : α ≠ 1 := by
    intro h1
    rw [h1] at hα_Φ
    have hsum : Polynomial.aeval (1 : K) Φ = (p : K) := by
      change Polynomial.aeval (1 : K) (Polynomial.cyclotomic p (ZMod 2)) = (p : K)
      rw [Polynomial.cyclotomic_prime (ZMod 2) p]
      simp
    rw [hsum] at hα_Φ
    rcases hodd with ⟨k, rfl⟩
    have h2 : (2 : K) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      have hmap := congrArg (algebraMap (ZMod 2) K) h2z
      simpa only [map_ofNat, map_zero] using hmap
    have h1eq : ((2 * k + 1 : ℕ) : K) = 1 := by
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [h1eq] at hα_Φ
    exact one_ne_zero hα_Φ
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hα_pow
    exact zero_ne_one hα_pow
  let u : Kˣ := Units.mk0 α hα_ne0
  have hu_pow : u ^ p = 1 := by
    ext
    simpa [u] using hα_pow
  have hu_ne1 : u ≠ 1 := by
    intro h1
    exact hα_ne1 (congrArg Units.val h1)
  have hu_ord : orderOf u = p := by
    have hdvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hu_pow
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact hp_eq
  have hp_dvd_units : p ∣ Fintype.card Kˣ := by
    rw [← hu_ord]
    exact orderOf_dvd_card
  have hcard_units : Fintype.card Kˣ = 2 ^ g.natDegree - 1 := by
    rw [Fintype.card_units, hcardK]
  rw [hcard_units] at hp_dvd_units
  have h2_pow_ge : 1 ≤ 2 ^ g.natDegree := Nat.one_le_pow _ _ (by decide)
  have h2_mod : (2 : ZMod p) ^ g.natDegree = 1 := by
    have h0 : ((2 ^ g.natDegree - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_units
    rw [Nat.cast_sub h2_pow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hord_dvd : p - 1 ∣ g.natDegree := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h2_mod
  have hle : p - 1 ≤ g.natDegree := Nat.le_of_dvd (by omega) hord_dvd
  omega

/-- `pi-HQC-128` cyclotomic irreducibility over `GF(2)`: `Φ_26947(X)` is irreducible in `(ZMod 2)[X]`. -/
theorem cyclotomic_26947_irreducible_zmod2 :
    Irreducible (Polynomial.cyclotomic 26947 (ZMod 2)) ∧
      (Polynomial.X ^ 26947 - 1 : (ZMod 2)[X]) =
        (Polynomial.X - 1) * Polynomial.cyclotomic 26947 (ZMod 2) :=
  cyclotomic_irreducible_zmod2_of_orderOf_two
    prime_and_orderOf_two_26947.1 ⟨13473, rfl⟩ prime_and_orderOf_two_26947.2

/-- `pi-HQC-192` cyclotomic irreducibility over `GF(2)`: `Φ_59083(X)` is irreducible in `(ZMod 2)[X]`. -/
theorem cyclotomic_59083_irreducible_zmod2 :
    Irreducible (Polynomial.cyclotomic 59083 (ZMod 2)) ∧
      (Polynomial.X ^ 59083 - 1 : (ZMod 2)[X]) =
        (Polynomial.X - 1) * Polynomial.cyclotomic 59083 (ZMod 2) :=
  cyclotomic_irreducible_zmod2_of_orderOf_two
    prime_and_orderOf_two_59083.1 ⟨29541, rfl⟩ prime_and_orderOf_two_59083.2

/-- `pi-HQC-256` cyclotomic irreducibility over `GF(2)`: `Φ_98869(X)` is irreducible in `(ZMod 2)[X]`. -/
theorem cyclotomic_98869_irreducible_zmod2 :
    Irreducible (Polynomial.cyclotomic 98869 (ZMod 2)) ∧
      (Polynomial.X ^ 98869 - 1 : (ZMod 2)[X]) =
        (Polynomial.X - 1) * Polynomial.cyclotomic 98869 (ZMod 2) :=
  cyclotomic_irreducible_zmod2_of_orderOf_two
    prime_and_orderOf_two_98869.1 ⟨49434, rfl⟩ prime_and_orderOf_two_98869.2

end PiHqc
