import Intervals
import Result

/-! The verified length-114 cut applied to a long interval. -/

namespace GreenSparse

theorem red_at_least_21 {w : ℕ → Bool} {N : ℕ} (hN : 342 ≤ N)
    (hr : NoRedTriple w N) (hh : AllProgressionsHit w N) :
    21 ≤ (redSites w N).card :=
  mul_count (k := 114) (blocks := 3) (bound := 7) hr hh hN
    (fun _ hr' hh' => lowerBound114 hr' hh')

end GreenSparse

#print axioms GreenSparse.red_at_least_21
