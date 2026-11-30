import PalMirror

/-! Kernel witnesses at the two last feasible parity lengths. -/

namespace GreenSparse

private def mask337 : ℕ := 46790999921330424625831457801264339858087666581504

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check337 : orbitFormula 337 (fun i => mask337.testBit i) = true := by
  decide +kernel

theorem pal337 : PalGood 337 := (exists_formula_iff 337).mp ⟨_,check337⟩

private def mask346 : ℕ := 187083629323924422666551243157118251202509153503232

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check346 : orbitFormula 346 (fun i => mask346.testBit i) = true := by
  decide +kernel

theorem pal346 : PalGood 346 := (exists_formula_iff 346).mp ⟨_,check346⟩

/-- The two parity classes have separate sharp cutoffs. -/
theorem pal_cutoffs (h339 : ¬PalGood 339) (h348 : ¬PalGood 348) (n : ℕ) :
    PalGood n ↔ (n%2=1 ∧ n≤337) ∨ (n%2=0 ∧ n≤346) := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · right
      refine ⟨hn,?_⟩
      by_contra! hgt
      have he : n = 348+2*((n-348)/2) := by omega
      rw [he] at h
      exact h348 (pal_slice h)
    · left
      refine ⟨hn,?_⟩
      by_contra! hgt
      have he : n = 339+2*((n-339)/2) := by omega
      rw [he] at h
      exact h339 (pal_slice h)
  · rintro (⟨ho,hn⟩ | ⟨he,hn⟩)
    · have h : PalGood (n+2*((337-n)/2)) := by
        rw [show n+2*((337-n)/2)=337 by omega]
        exact pal337
      exact pal_slice h
    · have h : PalGood (n+2*((346-n)/2)) := by
        rw [show n+2*((346-n)/2)=346 by omega]
        exact pal346
      exact pal_slice h

end GreenSparse

#print axioms GreenSparse.pal337
#print axioms GreenSparse.pal346
#print axioms GreenSparse.pal_cutoffs
