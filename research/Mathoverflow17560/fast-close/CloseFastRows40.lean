import CloseRow

namespace TwoBasesClose

def CloseFastRows40.rows : List (ℕ × ℕ) := [
  (8663807821502, 320466996151616048241),
  (8725223643660, 324075044824586427380),
  (8747788696909, 325404435536190338718),
  (8767423869867, 326562849647334479011)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem CloseFastRows40.checked : CloseFastRows40.rows.all rowOK = true := by
  decide +kernel

end TwoBasesClose
