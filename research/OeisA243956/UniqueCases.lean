import TwinSums

namespace TwinSums

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem representatives_2124 : unorderedWitnesses 2124 = [577] := by decide +kernel

theorem representatives_2521 : unorderedWitnesses 2521 = [298] := by decide +kernel

theorem representatives_2636 : unorderedWitnesses 2636 = [238] := by decide +kernel

theorem representatives_4016 : unorderedWitnesses 4016 = [1953] := by decide +kernel

end TwinSums

#print axioms TwinSums.representatives_2124
#print axioms TwinSums.representatives_2521
#print axioms TwinSums.representatives_2636
#print axioms TwinSums.representatives_4016
