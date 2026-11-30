import CloseBounded
import CloseFastLog

namespace TwoBasesClose

def rowOK (p : ℕ × ℕ) : Bool :=
  checkRowWith (fastLower closeGrid) (fastUpper closeGrid) p.1 p.2 &&
    decide (p.1 ≠ 2^p.1.log2)

theorem close_row_excluded {x : ℝ} {m label : ℕ}
    (hm : (2 : ℝ)^x = m) (h : rowOK (m,label) = true) :
    ¬ ∃ n : ℕ, (3 : ℝ)^x = n := by
  rintro ⟨n, hn⟩
  change (checkRowWith (fastLower closeGrid) (fastUpper closeGrid) m label &&
    decide (m ≠ 2^m.log2)) = true at h
  have hrow : checkRowWith (fastLower closeGrid) (fastUpper closeGrid) m label = true := by
    cases hv : checkRowWith (fastLower closeGrid) (fastUpper closeGrid) m label
    · simp [hv] at h
    · rfl
  rw [hrow, Bool.true_and] at h
  have hnop := of_decide_eq_true h
  obtain ⟨j, rfl⟩ := row_sound_with (fun _ h => close_fast_bounds h) hm hn hrow
  rw [Real.rpow_natCast] at hm
  have he : m = (2 : ℕ)^j := by exact_mod_cast hm.symm
  have hlog : m.log2 = j := by rw [he, Nat.log2_two_pow]
  exact hnop (by simpa only [hlog] using he)

end TwoBasesClose
