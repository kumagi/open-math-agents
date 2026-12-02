import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace GoldbachPrimeBlocks
open Finset

theorem prime_iff_coprime {n B : ℕ} (hB : 1 ≤ B) (hn : B < n) (hc : n < (B+1)^2) :
    n.Prime ↔ n.Coprime (primorial B) := by
  constructor
  · intro hp
    rw [hp.coprime_iff_not_dvd,hp.dvd_primorial_iff]
    omega
  · intro h
    by_contra hh
    have hmf := Nat.minFac_sq_le_self (by omega : 0 < n) hh
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd : n.minFac ≤ B := by_contra fun h' => by
      have ht : B+1 ≤ n.minFac := by omega
      have := Nat.pow_le_pow_left ht 2
      omega
    have hd1 := h.coprime_dvd_left (Nat.minFac_dvd n)
    have hd2 := hp.dvd_primorial_iff.mpr hd
    exact (hp.coprime_iff_not_dvd.mp hd1) hd2

def blockProduct (wheel start : ℕ) : ℕ → ℕ
  | 0 => 1
  | len + 1 => blockProduct wheel start len *
      (if Nat.gcd (start+len) wheel = 1 then start+len else 1)

private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, primorial_eq_prod_primesLE]
  split_ifs with hp
  · rw [prod_insert (Nat.notMem_primesLE n), mul_comm]
  · simp

theorem primorial_block {wheel B a : ℕ} (hw : wheel = primorial B) (hB : 1 ≤ B) (ha : B ≤ a)
    (len : ℕ) (hc : a+len < (B+1)^2) :
    primorial (a+len) = primorial a * blockProduct wheel (a+1) len := by
  induction len with
  | zero => simp [blockProduct]
  | succ k ih =>
    rw [Nat.add_succ, primorial_step, ih (by omega), blockProduct, mul_assoc]
    have he : a+1+k = a+k+1 := by omega
    rw [he]
    have hp := prime_iff_coprime hB (by omega : B < a+k+1) (by omega : a+k+1 < (B+1)^2)
    by_cases hpr : (a+k+1).Prime
    · simp [hpr,hw, (hp.mp hpr : Nat.gcd (a+k+1) (primorial B) = 1)]
    · have hng : Nat.gcd (a+k+1) (primorial B) ≠ 1 := fun h => hpr (hp.mpr h)
      simp [hpr,hw,hng]

theorem theta_block {wheel B a : ℕ} (hw : wheel = primorial B) (hB : 1 ≤ B) (ha : B ≤ a)
    (len : ℕ) (hc : a+len < (B+1)^2) :
    Chebyshev.theta (a+len : ℕ) = Chebyshev.theta a +
      Real.log (blockProduct wheel (a+1) len : ℕ) := by
  have h := primorial_block hw hB ha len hc
  have hb : 0 < blockProduct wheel (a+1) len := by
    have hh := primorial_pos (a+len)
    rw [h] at hh
    exact Nat.pos_of_mul_pos_left hh
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial]
  rw [Nat.floor_natCast,Nat.floor_natCast,h,Nat.cast_mul,Real.log_mul] <;>
    exact_mod_cast (by first | exact (primorial_pos a).ne' | exact hb.ne')

#print axioms theta_block
end GoldbachPrimeBlocks
