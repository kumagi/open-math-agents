import TernaryLaw

namespace A256587CompositeLaw
open A256587TernaryLaw

theorem shift (r m k : ℕ) :
    summand (r+4*m*k)=summand r+m*(2*r*k+3*k+4*m*k^2) := by
  unfold summand
  rw [show (r+4*m*k+1)*(r+4*m*k+2)=(r+1)*(r+2)+(m*(2*r*k+3*k+4*m*k^2))*4 by ring]
  rw [Nat.add_mul_div_right _ _ (by decide)]

set_option maxRecDepth 8192 in
private theorem base : ∀ r : Fin 1764,
    (summand r%21=6 → summand r%441=27) ∧
    (summand r%21=3 → summand r%9=0 ∨ summand r%49=3) := by decide +kernel

theorem lifts (i : ℕ) :
    (summand i%21=6 → summand i%441=27) ∧
    (summand i%21=3 → summand i%9=0 ∨ summand i%49=3) := by
  have hs := shift (i%1764) 441 (i/1764)
  change summand (i%1764+1764*(i/1764))=_ at hs
  rw [Nat.mod_add_div] at hs
  have hh := base ⟨i%1764,by omega⟩
  dsimp only at hh
  omega

theorem necessary (i j k : ℕ) (hi : summand i%21=3) (hj : summand j%21=6)
    (hk : summand k%21=6) :
    let n := summand i+summand j+summand k
    n%21=15 ∧ (n%9=0 ∨ n%49=8) := by
  have hy := (lifts j).1 hj
  have hz := (lifts k).1 hk
  have hx := (lifts i).2 hi
  dsimp only
  omega

theorem nine_classes (n : ℕ) :
    (n%21=15 ∧ (n%9=0 ∨ n%49=8)) ↔
    n%441 ∈ ([36,57,99,162,204,225,288,351,414] : List ℕ) := by
  have table : ∀ r : Fin 441,
    ((r:ℕ)%21=15 ∧ ((r:ℕ)%9=0 ∨ (r:ℕ)%49=8)) ↔
      (r:ℕ) ∈ ([36,57,99,162,204,225,288,351,414] : List ℕ) := by decide +kernel
  have h := table ⟨n%441,by omega⟩
  dsimp only at h
  have h1 : n%441%21=n%21 := Nat.mod_mod_of_dvd _ (by decide)
  have h2 : n%441%9=n%9 := Nat.mod_mod_of_dvd _ (by decide)
  have h3 : n%441%49=n%49 := Nat.mod_mod_of_dvd _ (by decide)
  simpa only [h1,h2,h3] using h

#print axioms necessary
#print axioms nine_classes
end A256587CompositeLaw
