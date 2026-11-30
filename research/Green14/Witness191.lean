import Sparse

/-! The 15-red witness on a board of 191 consecutive sites. -/

namespace GreenSparse

private def witnessMask191 : ℕ := 0x100020002040010a0012000400008100008002040000

def witness191 (i : ℕ) : Bool := witnessMask191.testBit i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem red_check191 :
    (List.range 95).all (fun i =>
      (witnessMask191 &&& (witnessMask191 >>> (i+1)) &&&
        (witnessMask191 >>> (2*(i+1)))) == 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blue_check191 :
    (List.range 10).all (fun i =>
      (List.range (191-18*(i+1))).all (fun a =>
        (List.range 19).any (fun t => witness191 (a+t*(i+1))))) = true := by
  decide +kernel

theorem witness191_red : NoRedTriple witness191 191 := by
  intro x y z hxy hyz hz he hx hy
  let d := y-x
  have hd : 0 < d := by dsimp [d]; omega
  have hxyd : d+x = y := by dsimp [d]; omega
  have hxzd : 2*d+x = z := by dsimp [d]; omega
  have hr : d-1 < 95 := by omega
  obtain hc := List.all_eq_true.mp red_check191 (d-1) (List.mem_range.mpr hr)
  have eq : d-1+1 = d := by omega
  simp only [eq, beq_iff_eq] at hc
  have hc' := congrArg (fun t : ℕ => t.testBit x) hc
  have hzero : (0 : ℕ).testBit x = false := by simp
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, hxyd, hxzd, hzero] at hc'
  change (witness191 x && witness191 y && witness191 z) = false at hc'
  simpa [hx, hy] using hc'

theorem witness191_blue : AllProgressionsHit witness191 191 := by
  intro a d hd had
  have hr : d-1 < 10 := by omega
  obtain hc := List.all_eq_true.mp blue_check191 (d-1) (List.mem_range.mpr hr)
  have eq : d-1+1 = d := by omega
  simp only [eq] at hc
  have ha : a < 191-18*d := by omega
  obtain ht := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  obtain ⟨t, ht, hs⟩ := List.any_eq_true.mp ht
  exact ⟨t, List.mem_range.mp ht, hs⟩

set_option maxRecDepth 100000 in
theorem witness191_card : (redSites witness191 191).card = 15 := by decide +kernel

theorem exists_exactly_fifteen_191 :
    ∃ w, NoRedTriple w 191 ∧ AllProgressionsHit w 191 ∧ (redSites w 191).card = 15 :=
  ⟨witness191, witness191_red, witness191_blue, witness191_card⟩

set_option maxRecDepth 100000 in
theorem exists_exactly_fifteen_190 :
    ∃ w, NoRedTriple w 190 ∧ AllProgressionsHit w 190 ∧ (redSites w 190).card = 15 := by
  refine ⟨witness191, ?_, ?_, ?_⟩
  · intro x y z hxy hyz hz he
    exact witness191_red x y z hxy hyz (by omega) he
  · intro a d hd ha
    exact witness191_blue a d hd (by omega)
  · decide +kernel

end GreenSparse

#print axioms GreenSparse.exists_exactly_fifteen_190
#print axioms GreenSparse.exists_exactly_fifteen_191
