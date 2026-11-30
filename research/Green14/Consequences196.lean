import Intervals

/-! Apply the two short-interval red-count bounds to the 348-site board. -/

namespace GreenSparse

theorem twenty_seven_red_from_short_bounds
    (short : ∀ w : ℕ → Bool, NoRedTriple w 152 → AllProgressionsHit w 152 →
      11 ≤ (redSites w 152).card)
    (long : ∀ w : ℕ → Bool, NoRedTriple w 196 → AllProgressionsHit w 196 →
      16 ≤ (redSites w 196).card)
    {w : ℕ → Bool} {N : ℕ} (hN : 348 ≤ N)
    (hr : NoRedTriple w N) (hb : AllProgressionsHit w N) :
    27 ≤ (redSites w N).card :=
  add_count hr hb hN short long

end GreenSparse

#print axioms GreenSparse.twenty_seven_red_from_short_bounds
