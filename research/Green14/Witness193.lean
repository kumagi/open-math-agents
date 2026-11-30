import Sparse

/-! The 15-red witness on a board of 193 consecutive sites. -/

namespace GreenSparse

private def witnessMask193 : ℕ := 0x40200080500008001000062000080100400200010000

def witness193 (i : ℕ) : Bool := witnessMask193.testBit i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem red_check193 :
    (List.range 96).all (fun i =>
      (witnessMask193 &&& (witnessMask193 >>> (i+1)) &&&
        (witnessMask193 >>> (2*(i+1)))) == 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blue_check193 :
    (List.range 10).all (fun i =>
      (List.range (193-18*(i+1))).all (fun a =>
        (List.range 19).any (fun t => witness193 (a+t*(i+1))))) = true := by
  decide +kernel

theorem witness193_red : NoRedTriple witness193 193 := by
  intro x y z hxy hyz hz he hx hy
  let d := y-x
  have hd : 0 < d := by dsimp [d]; omega
  have hxyd : d+x = y := by dsimp [d]; omega
  have hxzd : 2*d+x = z := by dsimp [d]; omega
  have hr : d-1 < 96 := by omega
  obtain hc := List.all_eq_true.mp red_check193 (d-1) (List.mem_range.mpr hr)
  have eq : d-1+1 = d := by omega
  simp only [eq, beq_iff_eq] at hc
  have hc' := congrArg (fun t : ℕ => t.testBit x) hc
  have hzero : (0 : ℕ).testBit x = false := by simp
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, hxyd, hxzd, hzero] at hc'
  change (witness193 x && witness193 y && witness193 z) = false at hc'
  simpa [hx, hy] using hc'

theorem witness193_blue : AllProgressionsHit witness193 193 := by
  intro a d hd had
  have hr : d-1 < 10 := by omega
  obtain hc := List.all_eq_true.mp blue_check193 (d-1) (List.mem_range.mpr hr)
  have eq : d-1+1 = d := by omega
  simp only [eq] at hc
  have ha : a < 193-18*d := by omega
  obtain ht := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  obtain ⟨t, ht, hs⟩ := List.any_eq_true.mp ht
  exact ⟨t, List.mem_range.mp ht, hs⟩

set_option maxRecDepth 100000 in
theorem witness193_card : (redSites witness193 193).card = 15 := by decide +kernel


set_option maxRecDepth 100000 in
private theorem witness193_card190 : (redSites witness193 190).card = 15 := by
  decide +kernel

theorem exists_exactly_fifteen_190_through_193 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 193) :
    ∃ w, NoRedTriple w n ∧ AllProgressionsHit w n ∧ (redSites w n).card = 15 := by
  refine ⟨witness193, ?_, ?_, ?_⟩
  · intro x y z hxy hyz hz he
    exact witness193_red x y z hxy hyz (hz.trans_le hhi) he
  · intro a d hd ha
    exact witness193_blue a d hd (ha.trans_le hhi)
  · have mono : Monotone (fun n : ℕ => (redSites witness193 n).card) := by
      intro a b hab
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
    exact le_antisymm (witness193_card ▸ mono hhi) (witness193_card190 ▸ mono hlo)

end GreenSparse

#print axioms GreenSparse.exists_exactly_fifteen_190_through_193
