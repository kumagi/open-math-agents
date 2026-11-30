import PrimeData

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem table_checked : sequenceOK 0 primes = true := by decide +kernel

end A248197

#print axioms A248197.table_checked
