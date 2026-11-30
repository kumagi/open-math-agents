import Sparse

/-! A packed coloring witness and finite checks of its arithmetic progressions. -/

namespace GreenSparse

def witnessColor (mask i : ℕ) : Bool := mask.testBit i

def redWitnessCheck (mask n : ℕ) : Bool :=
  (List.range ((n-1)/2)).all (fun i =>
    (mask &&& (mask >>> (i+1)) &&& (mask >>> (2*(i+1)))) == 0)

def blueWitnessCheck (mask n : ℕ) : Bool :=
  (List.range ((n-1)/18)).all (fun i =>
    (List.range (n-18*(i+1))).all (fun a =>
      (List.range 19).any (fun t => witnessColor mask (a+t*(i+1)))))

theorem redWitnessCheck_sound {mask n : ℕ} (hcheck : redWitnessCheck mask n = true) :
    NoRedTriple (witnessColor mask) n := by
  intro x y z hxy hyz hz he hx hy
  let d := y-x
  have hd : 0 < d := by dsimp [d]; omega
  have hxy' : d+x = y := by dsimp [d]; omega
  have hxz' : 2*d+x = z := by dsimp [d]; omega
  have hr : d-1 < (n-1)/2 := by omega
  obtain hc := List.all_eq_true.mp hcheck (d-1) (List.mem_range.mpr hr)
  have eq : d-1+1 = d := by omega
  simp only [eq, beq_iff_eq] at hc
  have hc' := congrArg (fun t : ℕ => t.testBit x) hc
  have hzero : (0 : ℕ).testBit x = false := by simp
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, hxy', hxz', hzero] at hc'
  change (witnessColor mask x && witnessColor mask y && witnessColor mask z) = false at hc'
  simpa [hx, hy] using hc'

theorem blueWitnessCheck_sound {mask n : ℕ} (hcheck : blueWitnessCheck mask n = true) :
    AllProgressionsHit (witnessColor mask) n := by
  intro a d hd ha
  have hr : d-1 < (n-1)/18 := by omega
  obtain hc := List.all_eq_true.mp hcheck (d-1) (List.mem_range.mpr hr)
  have eq : d-1+1 = d := by omega
  simp only [eq] at hc
  have ha' : a < n-18*d := by omega
  obtain ht := List.all_eq_true.mp hc a (List.mem_range.mpr ha')
  obtain ⟨t, ht, hs⟩ := List.any_eq_true.mp ht
  exact ⟨t, List.mem_range.mp ht, hs⟩

theorem witness_on_prefixes {mask low high count : ℕ}
    (hred : redWitnessCheck mask high = true) (hblue : blueWitnessCheck mask high = true)
    (hcountLow : (redSites (witnessColor mask) low).card = count)
    (hcountHigh : (redSites (witnessColor mask) high).card = count)
    {n : ℕ} (hlo : low ≤ n) (hhi : n ≤ high) :
    ∃ w, NoRedTriple w n ∧ AllProgressionsHit w n ∧ (redSites w n).card = count := by
  refine ⟨witnessColor mask, ?_, ?_, ?_⟩
  · intro x y z hxy hyz hz he
    exact redWitnessCheck_sound hred x y z hxy hyz (hz.trans_le hhi) he
  · intro a d hd ha
    exact blueWitnessCheck_sound hblue a d hd (ha.trans_le hhi)
  · have mono : Monotone (fun j : ℕ => (redSites (witnessColor mask) j).card) := by
      intro a b hab
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
    exact le_antisymm (hcountHigh ▸ mono hhi) (hcountLow ▸ mono hlo)

end GreenSparse
