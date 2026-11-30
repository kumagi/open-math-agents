import Bounded

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowIndices08 := List.range' 104 12

theorem rowChunk08 : rowIndices08.all (fun i => rowOK (i+1) (witnesses.getD i 0)) = true := by decide +kernel

end A248197
