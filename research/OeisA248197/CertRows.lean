import Bounded

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rows_checked :
    (List.range limit).all (fun i => rowOK (i+1) (witnesses.getD i 0)) = true := by
  decide +kernel

end A248197

#print axioms A248197.rows_checked
