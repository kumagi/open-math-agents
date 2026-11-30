import WitnessCheck

/-! A checked 16-red coloring on all lengths from 198 through 199. -/

namespace GreenSparse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_exactly_sixteen_198_through_199 (n : ℕ) (hlo : 198 ≤ n) (hhi : n ≤ 199) :
    ∃ w, NoRedTriple w n ∧ AllProgressionsHit w n ∧ (redSites w n).card = 16 :=
  witness_on_prefixes (mask := 0x200004003000040a000100020003440000800400008000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlo hhi

end GreenSparse

#print axioms GreenSparse.exists_exactly_sixteen_198_through_199
