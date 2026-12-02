import EFunctionBase

/-! Rational coefficient identities for the differential system used to
specialize the unperturbed half-linear factorial series. -/
namespace Erdos270Binary
open Nat

def scaledJ (k : ℕ) : ℚ := (27/4:ℚ)^k * (factorial (2*k):ℚ)/factorial (3*k+1)
def scaledH (k : ℕ) : ℚ := scaledJ k/(3*k+2:ℕ)
def scaledG (k : ℕ) : ℚ := scaledH k/(3*(k+1):ℕ)

theorem j_normalized (k : ℕ) :
    (factorial k:ℚ)*scaledJ k =
      (27/4:ℚ)^k/((choose (3*k) k:ℚ)*(3*k+1:ℕ)) := by
  have hc := choose_mul_factorial_mul_factorial (show k≤3*k by omega)
  rw [show 3*k-k=2*k by omega] at hc
  have h := congrArg (fun n : ℕ => (n:ℚ)) hc
  push_cast at h
  have hp : (0:ℚ)<choose (3*k) k := by exact_mod_cast choose_pos (by omega : k≤3*k)
  unfold scaledJ
  rw [factorial_succ (3*k)]
  push_cast
  field_simp
  linear_combination h

theorem j_step (k : ℕ) :
    ((k:ℚ)+2/3)*(k+4/3)*scaledJ (k+1)=(k+1/2)*scaledJ k := by
  unfold scaledJ
  rw [show 2*(k+1)=2*k+2 by omega,show 3*(k+1)+1=3*k+4 by omega,
      factorial_succ (2*k+1),factorial_succ (2*k),
      factorial_succ (3*k+3),factorial_succ (3*k+2),factorial_succ (3*k+1),pow_succ]
  push_cast
  field_simp
  ring

theorem h_from_j (k : ℕ) :
    scaledH k=2*(scaledJ k-(k+4/3:ℚ)*scaledJ (k+1)) := by
  have h := j_step k
  unfold scaledH
  push_cast
  field_simp
  linear_combination 18*h

theorem paired_coeff (k : ℕ) :
    (27/4:ℚ)^k*baseCoeff k=(5/3:ℚ)*scaledH k-scaledG k := by
  unfold baseCoeff scaledG scaledH scaledJ
  rw [factorial_succ (3*k+2),factorial_succ (3*k+1)]
  push_cast
  field_simp
  ring

/-- Flipping every odd bit changes the pair by three halves of the next
unscaled J coefficient. -/
theorem ceiling_difference (k : ℕ) :
    ((factorial (2*k+1):ℚ)/factorial (3*k+3))-
      ((factorial (2*k+1):ℚ)/factorial (3*k+4)) =
      (3/2:ℚ)*(factorial (2*k+2):ℚ)/factorial (3*k+4) := by
  rw [factorial_succ (3*k+3),factorial_succ (2*k+1)]
  push_cast
  field_simp
  ring

#print axioms ceiling_difference
/-- The coefficient equations for a polynomial primitive force every
positive coefficient to be nonzero, contradicting finite support. -/
theorem no_polynomial_primitive (v : ℕ → ℚ) (h0 : v 0/9= -2/3)
    (h : ∀ d : ℕ, -((d:ℚ)+1/2)*v d+(1/9-((d:ℚ)+1)^2)*v (d+1)=
      (if d=0 then 2 else 0)) : ∀ k : ℕ, v (k+1)≠0 := by
  have h1 := h 0
  norm_num at h1
  intro k
  induction k with
  | zero => intro hz; rw [hz] at h1; linarith
  | succ k ih =>
    intro hz
    have hk := h (k+1)
    rw [if_neg (by omega),hz,mul_zero,add_zero] at hk
    have hpos : (0:ℚ)<(k+1:ℕ)+1/2 := by positivity
    exact ih ((mul_eq_zero.mp hk).resolve_left (neg_ne_zero.mpr hpos.ne'))

#print axioms no_polynomial_primitive
#print axioms j_normalized
#print axioms j_step
#print axioms h_from_j
#print axioms paired_coeff
end Erdos270Binary
