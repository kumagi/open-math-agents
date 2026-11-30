import Bounded

/-! Adjacent finite ranges can use different sound row verifiers. -/

namespace TwoBases

def SoundRange (start stop : ℕ) : Prop :=
  ∀ {x : ℝ} {m n : ℕ}, start ≤ m → m < stop →
    (2 : ℝ)^x = m → (3 : ℝ)^x = n → ∃ j : ℕ, x = j

theorem sound_range {test : ℕ → ℕ → Bool} {start stop : ℕ}
    (hrow : ∀ {x : ℝ} {m n z : ℕ}, (2 : ℝ)^x = m → (3 : ℝ)^x = n →
      test m z = true → ∃ j : ℕ, x = j)
    (hrange : CheckedRange test start stop) : SoundRange start stop := by
  intro x m n hlo hhi hm hn
  obtain ⟨z, hz⟩ := hrange m hlo hhi
  exact hrow hm hn hz

theorem join_sound_ranges {lo mid hi : ℕ} (left : SoundRange lo mid)
    (right : SoundRange mid hi) : SoundRange lo hi := by
  intro x m n hlo hhi hm hn
  by_cases h : m < mid
  · exact left hlo h hm hn
  · exact right (by omega) hhi hm hn

theorem bounded_exponent_of_sound_range {x : ℝ} {k : ℕ}
    (hrange : SoundRange 1 (2^k+1)) (h : x ≤ k)
    (h2 : ∃ m : ℕ, (2 : ℝ)^x = m) (h3 : ∃ n : ℕ, (3 : ℝ)^x = n) :
    ∃ j : ℕ, x = j := by
  obtain ⟨m,hm⟩ := h2
  obtain ⟨n,hn⟩ := h3
  have hpos : (0 : ℝ) < m := hm ▸ Real.rpow_pos_of_pos (by norm_num) x
  have hlo : 1 ≤ m := by exact_mod_cast hpos
  have hhi := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rw [Real.rpow_natCast, hm] at hhi
  have hmle : m ≤ (2 : ℕ)^k := by exact_mod_cast hhi
  exact hrange hlo (by omega) hm hn

end TwoBases
