import WitnessCheck

/-! A checked 15-red coloring on all lengths from 190 through 194. -/

namespace GreenSparse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_exactly_fifteen_190_through_194 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 194) :
    ∃ w, NoRedTriple w n ∧ AllProgressionsHit w n ∧ (redSites w n).card = 15 :=
  witness_on_prefixes (mask := 0x80001020001400024008080100008000102400040000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlo hhi

end GreenSparse

#print axioms GreenSparse.exists_exactly_fifteen_190_through_194
