import OMAReductions.R_oeis_a000959_R1

/-! Reusable evaluation of the lucky sieve and bounded verification of its dyadic mismatch. -/

namespace LuckyBounded

open OMA.S_oeis_a000959

/-- The sieve only moves each index to the right of its original position. -/
theorem lower_stage (k i : ℕ) : 2*i+1 ≤ s k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [s]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right i _)) 1).trans (ih _)

/-- A stage fixes positions at most twice its index plus one. -/
theorem fixed_step (k i : ℕ) (hi : i ≤ 2*k+1) : s (k+1) i = s k i := by
  have hp := lower_stage k (k+1)
  rw [s, Nat.div_eq_of_lt (by omega : i < s k (k+1)-1), Nat.add_zero]

theorem stable (k l i : ℕ) (hi : i ≤ 2*k+1) (hkl : k ≤ l) :
    s l i = s k i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction d with
  | zero => rfl
  | succ d =>
    rw [← Nat.add_assoc, fixed_step (k+d) i (by omega)]
    assumption

/-- Compose the inverse rank maps for the stored sieve steps. -/
def inverse : List ℕ → ℕ → ℕ
  | [], i => 2*i+1
  | L::rest, i => inverse rest (i+i/(L-1))

/-- The successive lucky strides, stored in reverse order. -/
def strides : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let earlier := strides k
    inverse earlier (k+1) :: earlier

theorem inverse_eq (k i : ℕ) : inverse (strides k) i = s k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [strides, inverse, s]
    rw [ih (k+1), ih]

theorem inverse_lucky (k i : ℕ) (hi : i ≤ 2*k+1) : inverse (strides k) i = lucky i := by
  rw [inverse_eq, lucky]
  by_cases hik : i ≤ k
  · exact stable i k i (by omega) hik
  · exact (stable k i i hi (by omega)).symm

/-- The needed prefix of the modified lucky word, reduced modulo four. -/
def residuePrefix (r : ℕ) : List ℤ :=
  let steps := strides (2*r)
  (List.range (4*r+1)).map fun i =>
    (if i=0 then 2 else if i=2 then 5 else (inverse steps i : ℤ)) % 4

theorem prefix_getD (r i : ℕ) (hi : i ≤ 4*r) :
    (residuePrefix r).getD i 0 = b 2 i % 4 := by
  rw [List.getD_eq_getElem?_getD]
  unfold residuePrefix
  rw [List.getElem?_map, List.getElem?_range (by omega : i < 4*r+1)]
  simp [b, inverse_lucky (2*r) i (by omega)]

/-- Check every eligible start for a difference in its shifted residue window. -/
def checkStride (r : ℕ) : Bool :=
  let residues := residuePrefix r
  (List.range (2*r+1)).all fun i => i == 0 ||
    (List.range (r+1)).any fun j => residues.getD (i+j+r) 0 != residues.getD (i+j) 0

theorem checkStride_sound (r i : ℕ) (hc : checkStride r = true) (hi : 1 ≤ i)
    (hu : i ≤ 2*r) : ∃ j ≤ r, b 2 (i+j+r) % 4 ≠ b 2 (i+j) % 4 := by
  have hused := List.all_eq_true.mp hc i (List.mem_range.mpr (by omega))
  change ((i == 0) || (List.range (r+1)).any (fun j =>
    (residuePrefix r).getD (i+j+r) 0 != (residuePrefix r).getD (i+j) 0)) = true at hused
  rw [beq_eq_false_iff_ne.mpr (by omega : i ≠ 0), Bool.false_or] at hused
  obtain ⟨j,hj,hm⟩ := List.any_eq_true.mp hused
  have hle := List.mem_range.mp hj
  rw [prefix_getD r (i+j+r) (by omega), prefix_getD r (i+j) (by omega)] at hm
  exact ⟨j, by omega, by simpa using hm⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem checked : (List.range 7).all (fun m => checkStride (2^(m+1))) = true := by
  decide +kernel

/-- The exact dyadic mismatch statement through stride 128. -/
theorem bounded_h2 (m i : ℕ) (hm : m ≤ 6) (hi : 1 ≤ i) (hu : i ≤ 2*2^(m+1)) :
    ∃ j ≤ 2^(m+1), b 2 (i+j+2^(m+1)) % 4 ≠ b 2 (i+j) % 4 :=
  checkStride_sound _ i (List.all_eq_true.mp checked m (List.mem_range.mpr (by omega))) hi hu

end LuckyBounded

#print axioms LuckyBounded.inverse_lucky
#print axioms LuckyBounded.checkStride_sound
#print axioms LuckyBounded.bounded_h2
