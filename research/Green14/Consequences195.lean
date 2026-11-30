import Intervals

/-! Apply the two short-interval red-count bounds to the 347-site board. -/

namespace GreenSparse

theorem twenty_seven_red_from_short_bounds
    (short : ∀ w : ℕ → Bool, NoRedTriple w 152 → AllProgressionsHit w 152 →
      11 ≤ (redSites w 152).card)
    (long : ∀ w : ℕ → Bool, NoRedTriple w 195 → AllProgressionsHit w 195 →
      16 ≤ (redSites w 195).card)
    {w : ℕ → Bool} {N : ℕ} (hN : 347 ≤ N)
    (hr : NoRedTriple w N) (hb : AllProgressionsHit w N) :
    27 ≤ (redSites w N).card :=
  add_count hr hb hN short long

end GreenSparse

#print axioms GreenSparse.twenty_seven_red_from_short_bounds
