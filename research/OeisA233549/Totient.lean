import FormalConjectures.OEIS.«233549»
import Mathlib

/-!
# A quadratic-prime consequence of A233549(iii)
-/

namespace TotientQuadraticPrimes

private def parityFactor (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

/-- Euler's totient is at least the square root of its argument, apart from
a factor of square root two if the argument is even. -/
theorem le_totient_sq_parity (n : ℕ) : n ≤ parityFactor n * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => decide
  | prime_pow p e hp he =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have hpw : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    by_cases ht : p = 2
    · subst p
      have h : 2 ∣ 2^k * 2 := dvd_mul_left 2 _
      simp only [parityFactor, h, if_pos, Nat.reduceSub, mul_one]
      calc
        2^k * 2 = 2 * (2^k * 1) := by ring
        _ ≤ 2 * (2^k)^2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hpw)
    · have hn : ¬ 2 ∣ p^k * p := by
        intro h
        have h' : 2 ∣ p^(k + 1) := by simpa only [pow_succ] using h
        exact ht ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          (Nat.prime_two.dvd_of_dvd_pow h')).symm
      rw [parityFactor, if_neg hn, one_mul]
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpp : p ≤ (p - 1)^2 := by
        calc
          p ≤ (p - 1) * 2 := by omega
          _ ≤ (p - 1)^2 := by rw [pow_two]; gcongr; omega
      calc
        p^k * p ≤ (p^k * p^k) * ((p - 1)^2) := by
          gcongr
          simpa using Nat.mul_le_mul_left (p^k) hpw
        _ = (p^k * (p - 1))^2 := by ring
  | coprime a b _ _ hab ha hb =>
    have hc : parityFactor (a*b) = parityFactor a * parityFactor b := by
      by_cases hA : 2 ∣ a <;> by_cases hB : 2 ∣ b
      · have h := Nat.dvd_gcd hA hB
        rw [hab.gcd_eq_one] at h
        exact ((by decide : ¬ (2 : ℕ) ∣ 1) h).elim
      all_goals simp [parityFactor, Nat.prime_two.dvd_mul, hA, hB]
    rw [Nat.totient_mul hab, hc, mul_pow]
    calc
      a * b ≤ (parityFactor a * a.totient^2) * (parityFactor b * b.totient^2) :=
        Nat.mul_le_mul ha hb
      _ = _ := by ring

theorem le_twice_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (le_totient_sq_parity n).trans <|
    Nat.mul_le_mul_right _ (by unfold parityFactor; split <;> decide)

/-- Every admissible candidate square is at least the input index. -/
theorem index_le_candidate_sq {n p : ℕ} (hp : 0 < p) (hpn : p < n) :
    n ≤ ((p + 1) * (n - p).totient)^2 := by
  let m := n - p
  have hm : 0 < m := Nat.sub_pos_of_lt hpn
  have hφ : 1 ≤ m.totient^2 :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.totient_pos.mpr hm).ne')
  have hpp : p + 2 ≤ (p + 1)^2 := by nlinarith
  calc
    n = p + m := by dsimp [m]; omega
    _ ≤ p + 2 * m.totient^2 := Nat.add_le_add_left (le_twice_totient_sq m) _
    _ ≤ p * m.totient^2 + 2 * m.totient^2 := by
      apply Nat.add_le_add_right
      simpa using Nat.mul_le_mul_left p hφ
    _ = (p + 2) * m.totient^2 := by ring
    _ ≤ (p + 1)^2 * m.totient^2 := Nat.mul_le_mul_right _ hpp
    _ = _ := by simp [m, mul_pow]

/-- On the progression 12 modulo 20 every eligible candidate root is
a multiple of four. -/
theorem four_dvd_candidate {n p : ℕ} (hn : n % 20 = 12) (hp : p.Prime) (hpn : p < n) :
    4 ∣ (p + 1) * (n - p).totient := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h5 : 5 ∣ n - 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have ht : 4 ∣ (n - 2).totient := by
      simpa [Nat.totient_prime Nat.prime_five] using Nat.totient_dvd_of_dvd h5
    exact dvd_mul_of_dvd_right ht _
  · have h2 : 2 ∣ p + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    by_cases hm : 2 < n - p
    · have ht : 2 ∣ (n - p).totient := even_iff_two_dvd.mp (Nat.totient_even hm)
      simpa using mul_dvd_mul h2 ht
    · have hm1 : n - p = 1 := by omega
      rw [hm1, Nat.totient_one, mul_one, Nat.dvd_iff_mod_eq_zero]
      omega

/-- The exact catalog conjecture implies arbitrarily large primes of
the form 16 t² + 1. -/
theorem a233549_implies_quad_primes (h : type_of% @OeisA233549.conjecture_3) (B : ℕ) :
    ∃ t > B, (16 * t^2 + 1).Prime := by
  let n := 20 * (B^2 + 1) + 12
  have hn : n % 20 = 12 := by dsimp [n]; omega
  obtain ⟨p, hpn, hp, hprime⟩ := h n (by dsimp [n]; omega) (by dsimp [n]; omega) (by
    dsimp [n]; omega)
  obtain ⟨t, ht⟩ := four_dvd_candidate hn hp hpn
  have hbound := index_le_candidate_sq hp.pos hpn
  rw [ht, mul_pow, show (4 : ℕ)^2 = 16 by decide] at hbound hprime
  refine ⟨t, ?_, hprime⟩
  by_contra! he
  have hg : 16 * t^2 ≤ 16 * B^2 := by gcongr
  have hh := hbound.trans hg
  dsimp [n] at hh
  omega

set_option maxRecDepth 12000 in
/-- The two explicitly excluded inputs really have no admissible witness. -/
theorem excluded_indices {n : ℕ} (h : n = 9 ∨ n = 16) :
    ¬ ∃ p < n, p.Prime ∧ Nat.Prime (((p + 1) * (n-p).totient)^2 + 1) := by
  rcases h with rfl | rfl <;>
    rintro ⟨p, hpn, hp, hq⟩ <;>
    interval_cases p <;>
    first
    | exact (by decide : ¬ Nat.Prime _) hp
    | exact (by decide : ¬ Nat.Prime _) hq

end TotientQuadraticPrimes

#print axioms TotientQuadraticPrimes.le_twice_totient_sq
#print axioms TotientQuadraticPrimes.index_le_candidate_sq
#print axioms TotientQuadraticPrimes.four_dvd_candidate
#print axioms TotientQuadraticPrimes.a233549_implies_quad_primes
#print axioms TotientQuadraticPrimes.excluded_indices
