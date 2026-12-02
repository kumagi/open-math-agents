import PeriodicHalfLinear
import Mathlib.NumberTheory.Chebyshev

/-! Denominators and successive ratios of the exact bit perturbations.
The denominator estimate retains leading constant one in K log K. -/
namespace Erdos270Binary
open Nat Finset Chebyshev

def bitDen (k : ℕ) := 2*(k+2).factorial*((3*k+4).choose (k+2))
def shortDen (K : ℕ) := 2*(K+2).factorial*lcmUpto (3*K+4)
def delta (k : ℕ) : ℚ := (3/2:ℚ)*((2*k+2).factorial:ℚ)/(3*k+4).factorial

theorem bit_denominator (k : ℕ) : delta k=3/(bitDen k:ℚ) := by
  have h := choose_mul_factorial_mul_factorial (show k+2≤3*k+4 by omega)
  rw [show 3*k+4-(k+2)=2*k+2 by omega] at h
  have hh := congrArg (fun v : ℕ => (v:ℚ)) h
  push_cast at hh
  have hc : (0:ℚ)<(3*k+4).choose (k+2) := by exact_mod_cast choose_pos (by omega : k+2≤3*k+4)
  unfold delta bitDen
  push_cast
  field_simp
  linear_combination hh

theorem common_bit_denominator {k K : ℕ} (hk : k≤K) : bitDen k ∣ shortDen K := by
  unfold bitDen shortDen
  have hl : lcmUpto (3*k+4) ∣ lcmUpto (3*K+4) := by
    unfold lcmUpto
    apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,by
      have := (Finset.mem_Icc.mp hi).2; omega⟩)
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (factorial_dvd_factorial (by omega)))
    ((choose_dvd_lcmUpto (by omega)).trans hl)

theorem delta_ratio (k : ℕ) :
    delta (k+1)*((3*k+5)*(3*k+6)*(3*k+7):ℕ)=delta k*((2*k+3)*(2*k+4):ℕ) := by
  unfold delta
  rw [show 2*(k+1)+2=2*k+4 by omega,show 3*(k+1)+4=3*k+7 by omega,
    factorial_succ (2*k+3),factorial_succ (2*k+2),factorial_succ (3*k+6),
    factorial_succ (3*k+5),factorial_succ (3*k+4)]
  push_cast
  field_simp
  ring

theorem short_den_log (K : ℕ) :
    Real.log (shortDen K:ℝ) ≤ Real.log 2+(K+2)*Real.log (K+2)+(Real.log 4+4)*(3*K+4) := by
  have hp : (0:ℝ)<(K+2).factorial := by exact_mod_cast factorial_pos _
  have hL : (0:ℝ)<lcmUpto (3*K+4) := by exact_mod_cast lcmUpto_pos _
  have hF := Real.log_le_log hp (show ((K+2).factorial:ℝ)≤((K+2:ℕ):ℝ)^(K+2) by
    exact_mod_cast factorial_le_pow (K+2))
  rw [Real.log_pow] at hF
  have hψ := psi_le_const_mul_self (x:=((3*K+4:ℕ):ℝ)) (by positivity)
  rw [psi_eq_log_lcmUpto] at hψ
  unfold shortDen
  push_cast
  rw [Real.log_mul (by positivity) hL.ne',Real.log_mul (by norm_num) hp.ne']
  push_cast at *
  linarith

/-- The small-prime part of a factorial already contains a large power
of a smaller factorial. -/
theorem factorial_blocks (m l : ℕ) : m.factorial^l ∣ (l*m).factorial := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,Nat.succ_mul]
    apply dvd_trans (Nat.mul_dvd_mul ih (dvd_refl m.factorial))
    exact Nat.factorial_mul_factorial_dvd_factorial_add _ _

#print axioms factorial_blocks
#print axioms bit_denominator
#print axioms common_bit_denominator
#print axioms delta_ratio
#print axioms short_den_log
end Erdos270Binary
