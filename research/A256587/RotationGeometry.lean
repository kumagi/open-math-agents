import Mathlib

/-! Three scaled orthogonal transformations with an extremal designated row. -/
namespace A256587Centers

def extreme (e o p : ℤ) : Prop :=
  (|e| ≤ |o| ∧ |e| ≤ |p|) ∨ (|o| ≤ |e| ∧ |p| ≤ |e|)

private lemma abs_order (a b : ℤ) :
    |a| ≤ |b| ↔ (a≤b ∧ -b≤a) ∨ (b≤a ∧ a ≤ -b) := by
  by_cases h : 0≤b
  · rw [abs_of_nonneg h,abs_le]; omega
  · rw [abs_of_neg (show b<0 by omega),abs_le]; omega

set_option maxHeartbeats 0 in
theorem rotation_choice (x y z : ℤ) :
    extreme (2*x+2*y+z) (x-2*y+2*z) (2*x-y-2*z) ∨
    extreme (2*x+y+2*z) (x+2*y-2*z) (2*x-2*y-z) ∨
    extreme (x+2*y+2*z) (2*x-2*y+z) (2*x+y-2*z) := by
  simp only [extreme,abs_order]
  omega

#print axioms rotation_choice
end A256587Centers
