import RowChunk00
import RowChunk01
import RowChunk02
import RowChunk03
import RowChunk04
import RowChunk05
import RowChunk06
import RowChunk07
import RowChunk08
import RowChunk09
import RowChunk10
import RowChunk11
import RowChunk12
import RowChunk13
import RowChunk14
import RowChunk15

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem row_layout : List.range limit = rowIndices00 ++ rowIndices01 ++ rowIndices02 ++ rowIndices03 ++ rowIndices04 ++ rowIndices05 ++ rowIndices06 ++ rowIndices07 ++ rowIndices08 ++ rowIndices09 ++ rowIndices10 ++ rowIndices11 ++ rowIndices12 ++ rowIndices13 ++ rowIndices14 ++ rowIndices15 := by decide +kernel

theorem rows_checked :
    (List.range limit).all (fun i => rowOK (i+1) (witnesses.getD i 0)) = true := by
  rw [row_layout]
  simp only [List.all_append, rowChunk00, rowChunk01, rowChunk02, rowChunk03, rowChunk04, rowChunk05, rowChunk06, rowChunk07, rowChunk08, rowChunk09, rowChunk10, rowChunk11, rowChunk12, rowChunk13, rowChunk14, rowChunk15, Bool.true_and]

end A248197

#print axioms A248197.rows_checked
