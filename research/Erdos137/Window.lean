import Mathlib

namespace Erdos137SimplePart

open Finset
open scoped BigOperators

/-- The product of the prime factors occurring exactly once. -/
def simplePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ^ 2 ∣ n), p

theorem prime_dvd_simplePart {p x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hd : p ∣ x) (hn : ¬ p^2 ∣ x) : p ∣ simplePart x := by
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hx.ne'⟩, hn⟩)

theorem simplePart_pos (x : ℕ) : 0 < simplePart x := by
  unfold simplePart
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

/-- A window of width twice a prime always contains a term with valuation one at that prime. -/
theorem valuation_one_in_interval {p : ℕ} (hp : p.Prime) (t : ℕ) :
    ∃ x ∈ Ioc t (t + 2*p), p ∣ x ∧ ¬ p^2 ∣ x := by
  let m := p * (t / p + 1)
  have hm : m = p * (t / p) + p := by simp [m, Nat.mul_add]
  have ht : t % p + p * (t / p) = t := Nat.mod_add_div t p
  have hr : t % p < p := Nat.mod_lt _ hp.pos
  have hmlo : t < m := by omega
  have hmhi : m + p ≤ t + 2*p := by omega
  have hmdvd : p ∣ m := dvd_mul_right _ _
  by_cases h : p^2 ∣ m
  · refine ⟨m+p, mem_Ioc.mpr ⟨by omega, hmhi⟩, dvd_add hmdvd dvd_rfl, ?_⟩
    intro h'
    have hbad : p^2 ∣ p := by simpa using Nat.dvd_sub h' h
    have hle := Nat.le_of_dvd hp.pos hbad
    nlinarith [hp.two_le]
  · exact ⟨m, mem_Ioc.mpr ⟨hmlo, by omega⟩, hmdvd, h⟩

/-- For fixed d, every window of width four d has some simple part greater than d. -/
theorem large_simplePart_in_interval (t d : ℕ) (hd : 0 < d) :
    ∃ x ∈ Ioc t (t + 4*d), d < simplePart x := by
  obtain ⟨p, hp, hsmall, hlarge⟩ := Nat.exists_prime_lt_and_le_two_mul d hd.ne'
  obtain ⟨x, hx, hpx, hp2x⟩ := valuation_one_in_interval hp t
  obtain ⟨hxlo, hxhi⟩ := mem_Ioc.mp hx
  refine ⟨x, mem_Ioc.mpr ⟨hxlo, by omega⟩, hsmall.trans_le ?_⟩
  exact Nat.le_of_dvd (simplePart_pos x) (prime_dvd_simplePart hp (by omega) hpx hp2x)

/-- If a t-dependent window is allowed, its width may be taken proportional to the e-th root of t. -/
theorem variable_window (t e : ℕ) (he : 0 < e) :
    ∃ x ∈ Ioc t (t + 4*(Nat.nthRoot e t + 1)), t < simplePart x ^ e := by
  obtain ⟨x, hx, hx'⟩ := large_simplePart_in_interval t (Nat.nthRoot e t + 1) (by omega)
  exact ⟨x, hx, (Nat.nthRoot_lt_iff he.ne').mp (by omega)⟩

theorem width_three_exception_at_47 (x : ℕ) (hx : x ∈ Ioc 47 50) :
    simplePart x ^ 3 ≤ 47 := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx
  interval_cases x <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem width_three_exception_at_27558254931 (x : ℕ)
    (hx : x ∈ Ioc 27558254931 27558254934) :
    simplePart x ^ 3 ≤ 27558254931 := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx
  have h₁ : (27558254932 : ℕ).primeFactors = {2, 13, 23021} := by
    rw [show (27558254932 : ℕ) = 2^2 * 13 * 23021^2 by norm_num]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) (by norm_num),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)]
    decide
  have h₂ : (27558254933 : ℕ).primeFactors = {11, 373, 1637} := by
    rw [show (27558254933 : ℕ) = 11^2 * 373^2 * 1637 by norm_num]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) (by norm_num),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 1637)]
    decide
  have h₃ : (27558254934 : ℕ).primeFactors = {2, 3, 7, 239, 547} := by
    rw [show (27558254934 : ℕ) = 2 * 3^2 * 7^2 * 239^2 * 547 by norm_num]
    iterate 4 rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_prime_pow (by decide) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) (by norm_num),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 547)]
    decide
  interval_cases x
  · unfold simplePart
    rw [h₁]
    decide +kernel
  · unfold simplePart
    rw [h₂]
    decide +kernel
  · unfold simplePart
    rw [h₃]
    decide +kernel

end Erdos137SimplePart

#print axioms Erdos137SimplePart.variable_window

#print axioms Erdos137SimplePart.width_three_exception_at_27558254931
