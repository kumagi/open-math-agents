import Intervals
import Result

/-! The length-133 local result yields a 22-red lower bound for the long board. -/

namespace GreenSparse

theorem red_at_least_22 {w : ℕ → Bool} {N : ℕ} (hN : 342 ≤ N)
    (hr : NoRedTriple w N) (hh : AllProgressionsHit w N) :
    22 ≤ (redSites w N).card := by
  apply add_count (k := 266) (m := 76) (left := 18) (right := 4) hr hh hN
  · intro v vr vh
    exact mul_count (k := 133) (blocks := 2) (bound := 9) vr vh le_rfl
      (fun _ hh₁ hh₂ => lowerBound133 hh₁ hh₂)
  · intro v vr vh
    exact mul_count (k := 19) (blocks := 4) (bound := 1) vr vh le_rfl
      (fun _ _ hh' => one_in_nineteen hh')

end GreenSparse

#print axioms GreenSparse.red_at_least_22
