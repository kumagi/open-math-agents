import Bounded

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowIndices07 := List.range' 92 12

theorem rowChunk07 : rowIndices07.all (fun i => rowOK (i+1) (witnesses.getD i 0)) = true := by decide +kernel

end A248197
