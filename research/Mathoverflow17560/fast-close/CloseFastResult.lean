import CloseFastRows00
import CloseFastRows01
import CloseFastRows02
import CloseFastRows03
import CloseFastRows04
import CloseFastRows05
import CloseFastRows06
import CloseFastRows07
import CloseFastRows08
import CloseFastRows09
import CloseFastRows10
import CloseFastRows11
import CloseFastRows12
import CloseFastRows13
import CloseFastRows14
import CloseFastRows15
import CloseFastRows16
import CloseFastRows17
import CloseFastRows18
import CloseFastRows19
import CloseFastRows20
import CloseFastRows21
import CloseFastRows22
import CloseFastRows23
import CloseFastRows24
import CloseFastRows25
import CloseFastRows26
import CloseFastRows27
import CloseFastRows28
import CloseFastRows29
import CloseFastRows30
import CloseFastRows31
import CloseFastRows32
import CloseFastRows33
import CloseFastRows34
import CloseFastRows35
import CloseFastRows36
import CloseFastRows37
import CloseFastRows38
import CloseFastRows39
import CloseFastRows40

namespace TwoBasesClose

attribute [local irreducible] CloseFastRows00.rows CloseFastRows01.rows CloseFastRows02.rows CloseFastRows03.rows CloseFastRows04.rows CloseFastRows05.rows CloseFastRows06.rows CloseFastRows07.rows CloseFastRows08.rows CloseFastRows09.rows CloseFastRows10.rows CloseFastRows11.rows CloseFastRows12.rows CloseFastRows13.rows CloseFastRows14.rows CloseFastRows15.rows CloseFastRows16.rows CloseFastRows17.rows CloseFastRows18.rows CloseFastRows19.rows CloseFastRows20.rows CloseFastRows21.rows CloseFastRows22.rows CloseFastRows23.rows CloseFastRows24.rows CloseFastRows25.rows CloseFastRows26.rows CloseFastRows27.rows CloseFastRows28.rows CloseFastRows29.rows CloseFastRows30.rows CloseFastRows31.rows CloseFastRows32.rows CloseFastRows33.rows CloseFastRows34.rows CloseFastRows35.rows CloseFastRows36.rows CloseFastRows37.rows CloseFastRows38.rows CloseFastRows39.rows CloseFastRows40.rows

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def closestChunks : List (List (ℕ × ℕ)) := [CloseFastRows00.rows, CloseFastRows01.rows, CloseFastRows02.rows, CloseFastRows03.rows, CloseFastRows04.rows, CloseFastRows05.rows, CloseFastRows06.rows, CloseFastRows07.rows, CloseFastRows08.rows, CloseFastRows09.rows, CloseFastRows10.rows, CloseFastRows11.rows, CloseFastRows12.rows, CloseFastRows13.rows, CloseFastRows14.rows, CloseFastRows15.rows, CloseFastRows16.rows, CloseFastRows17.rows, CloseFastRows18.rows, CloseFastRows19.rows, CloseFastRows20.rows, CloseFastRows21.rows, CloseFastRows22.rows, CloseFastRows23.rows, CloseFastRows24.rows, CloseFastRows25.rows, CloseFastRows26.rows, CloseFastRows27.rows, CloseFastRows28.rows, CloseFastRows29.rows, CloseFastRows30.rows, CloseFastRows31.rows, CloseFastRows32.rows, CloseFastRows33.rows, CloseFastRows34.rows, CloseFastRows35.rows, CloseFastRows36.rows, CloseFastRows37.rows, CloseFastRows38.rows, CloseFastRows39.rows, CloseFastRows40.rows]

theorem closest_chunk_checked {chunk : List (ℕ × ℕ)} (h : chunk ∈ closestChunks) :
    chunk.all rowOK = true := by
  simp only [closestChunks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact CloseFastRows00.checked | exact CloseFastRows01.checked | exact CloseFastRows02.checked | exact CloseFastRows03.checked | exact CloseFastRows04.checked | exact CloseFastRows05.checked | exact CloseFastRows06.checked | exact CloseFastRows07.checked | exact CloseFastRows08.checked | exact CloseFastRows09.checked | exact CloseFastRows10.checked | exact CloseFastRows11.checked | exact CloseFastRows12.checked | exact CloseFastRows13.checked | exact CloseFastRows14.checked | exact CloseFastRows15.checked | exact CloseFastRows16.checked | exact CloseFastRows17.checked | exact CloseFastRows18.checked | exact CloseFastRows19.checked | exact CloseFastRows20.checked | exact CloseFastRows21.checked | exact CloseFastRows22.checked | exact CloseFastRows23.checked | exact CloseFastRows24.checked | exact CloseFastRows25.checked | exact CloseFastRows26.checked | exact CloseFastRows27.checked | exact CloseFastRows28.checked | exact CloseFastRows29.checked | exact CloseFastRows30.checked | exact CloseFastRows31.checked | exact CloseFastRows32.checked | exact CloseFastRows33.checked | exact CloseFastRows34.checked | exact CloseFastRows35.checked | exact CloseFastRows36.checked | exact CloseFastRows37.checked | exact CloseFastRows38.checked | exact CloseFastRows39.checked | exact CloseFastRows40.checked

def closestRows : List (ℕ × ℕ) := closestChunks.flatten

theorem closest_cases_excluded {x : ℝ} {m label : ℕ} (hm : (2 : ℝ)^x = m)
    (h : (m, label) ∈ closestRows) : ¬ ∃ n : ℕ, (3 : ℝ)^x = n := by
  obtain ⟨chunk, hchunk, hrow⟩ := List.mem_flatten.mp h
  exact close_row_excluded hm (List.all_eq_true.mp (closest_chunk_checked hchunk) _ hrow)

end TwoBasesClose

#print axioms TwoBasesClose.closest_chunk_checked
#print axioms TwoBasesClose.closest_cases_excluded
