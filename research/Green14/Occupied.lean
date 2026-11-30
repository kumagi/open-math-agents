import ResidueReplay

/-! The list of residue supports to rule out for the 348-site word. -/

namespace GreenSparse.Residues

open Finset

def occupied (w : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (redSites w n).image (·%19)

theorem occupied_of_red {w : ℕ → Bool} {n i : ℕ} (hi : i < n) (hw : w i = true) :
    i%19 ∈ occupied w n :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hw⟩, rfl⟩

theorem first_six {w : ℕ → Bool} (hh : AllProgressionsHit w 348) :
    range 6 ⊆ occupied w 348 := by
  intro j hj
  have hlt := mem_range.mp hj
  obtain ⟨t, _, hw⟩ := hh j 19 (by decide) (by omega)
  have ht := occupied_of_red (n := 348) (by omega : j+t*19 < 348) hw
  rwa [show (j+t*19)%19 = j by omega] at ht

theorem small_support {w : ℕ → Bool} (hh : AllProgressionsHit w 348)
    (hc : (occupied w 348).card ≤ 7) : ∃ r, 6 ≤ r ∧ r ≤ 18 ∧
      ∀ i < 348, w i = true → i%19 < 6 ∨ i%19 = r := by
  let outside := occupied w 348 \ range 6
  have hd := card_sdiff_add_card_eq_card (first_six hh)
  have hone : outside.card ≤ 1 := by
    change outside.card+(range 6).card = (occupied w 348).card at hd
    simp at hd
    omega
  by_cases hempty : outside.Nonempty
  · obtain ⟨r, hr⟩ := hempty
    have hr1 : 6 ≤ r := by
      have h := (mem_sdiff.mp hr).2
      simpa using h
    have hr2 : r ≤ 18 := by
      obtain ⟨i, _, hi⟩ := mem_image.mp (mem_sdiff.mp hr).1
      have hmod := Nat.mod_lt i (by decide : 0 < 19)
      omega
    refine ⟨r, hr1, hr2, fun i hi hw => ?_⟩
    by_cases h : i%19 < 6
    · exact Or.inl h
    · have hmem : i%19 ∈ outside :=
        mem_sdiff.mpr ⟨occupied_of_red hi hw, by simpa using h⟩
      exact Or.inr (card_le_one.mp hone _ hmem _ hr)
  · refine ⟨6, le_rfl, by decide, fun i hi hw => Or.inl ?_⟩
    by_contra! h
    exact hempty ⟨i%19, mem_sdiff.mpr ⟨occupied_of_red hi hw, by simpa using h⟩⟩

/-- This mask forbids all residues except zero through five and the chosen extra class. -/
def initialMask (n r : ℕ) : ℕ :=
  bits ((List.range n).filter (fun i => decide (6 ≤ i%19 ∧ i%19 ≠ r)))

theorem initial_compatible {w : ℕ → Bool} {n r : ℕ}
    (h : ∀ i < n, w i = true → i%19 < 6 ∨ i%19 = r) :
    Compatible w n ⟨[], initialMask n r⟩ := by
  refine ⟨by simp [RedKnown], ?_⟩
  intro i hi hm
  simp only [initialMask, bit_mem_iff, List.mem_filter, decide_eq_true_eq] at hm
  by_contra! hn
  have ht : w i = true := by simpa using hn
  rcases h i hi ht with hlo | he
  · omega
  · exact hm.2.2 he

end GreenSparse.Residues

#print axioms GreenSparse.Residues.small_support
