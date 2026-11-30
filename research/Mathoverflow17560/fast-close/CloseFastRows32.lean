import CloseRow

namespace TwoBasesClose

def CloseFastRows32.rows : List (ℕ × ℕ) := [
  (1085534203686, 11913617119585327775),
  (1090605279293, 12001947846539779457),
  (1095009440117, 12078857112338432850),
  (1096715813260, 12108703985060163263)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem CloseFastRows32.checked : CloseFastRows32.rows.all rowOK = true := by
  decide +kernel

end TwoBasesClose
