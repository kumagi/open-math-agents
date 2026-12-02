import Centers

/-! An exact bridge from three generalized 18-gonal numbers to odd-median
representations. With Haensch–Kane's almost-universality theorem this covers
every sufficiently large odd input of the reduction. -/
namespace A256587Centers

private lemma square_residue (i : ℕ) : (2*i+3)^2%16=1 ∨ (2*i+3)^2%16=9 := by
  have h := (Nat.mod_modEq i 8).mul_left 2
  have h16 : (2*(i%8)+3)^2%16=(2*i+3)^2%16 := by
    have h' : (2*(i%8)+3)^2=(2*i+3)^2%16+16*((2*(i%8)+3)^2/16) := by
      have hh : 2*(i%8)+3 ≡ 2*i+3 [MOD 16] := by
        change (2*(i%8)+3)%16=(2*i+3)%16; omega
      have hhh := hh.pow 2
      change (2*(i%8)+3)^2%16=(2*i+3)^2%16 at hhh
      omega
    omega
  rw [← h16]
  have hi := Nat.mod_lt i (by decide : 0<8)
  interval_cases i%8 <;> decide

theorem from_ordered {i j k : ℕ} (h₁ : term i ≤ term j) (h₂ : term j ≤ term k)
    (ho : Odd (term j)) : represented (term i+term j+term k) := by
  let A := (2*i+3)^2
  let C := (2*k+3)^2
  have hi : term i=A/16 := term_square i
  have hk : term k=C/16 := term_square k
  refine ⟨j,term i+term k,A%16,C%16,ho,by omega,square_residue i,square_residue k,2*k+3,?_⟩
  simp only [one_mul]
  change C ≤ 16*(term i+term k)+A%16+C%16 ∧ C%16=C%16 ∧
    IsSquare (16*(term i+term k)+A%16+C%16-C) ∧ _ ∧ _ ∧ _
  have he : 16*(term i+term k)+A%16+C%16-C=A := by omega
  rw [he]
  exact ⟨by omega,rfl,⟨2*i+3,by simp [A,pow_two]⟩,rfl,by omega,by omega⟩

private lemma any_three_odd {i j k : ℕ} (hi : Odd (term i)) (hj : Odd (term j))
    (hk : Odd (term k)) : represented (term i+term j+term k) := by
  have common (a b c : ℕ) (h₁ : term a ≤ term b) (h₂ : term b ≤ term c)
      (ho : Odd (term b)) (he : term i+term j+term k=term a+term b+term c) :=
    he ▸ from_ordered h₁ h₂ ho
  by_cases h₁ : term i ≤ term j
  · by_cases h₂ : term j ≤ term k
    · exact common i j k h₁ h₂ hj rfl
    · by_cases h₃ : term i ≤ term k
      · exact common i k j h₃ (by omega) hk (by omega)
      · exact common k i j (by omega) h₁ hi (by omega)
  · by_cases h₂ : term i ≤ term k
    · exact common j i k (by omega) h₂ hi (by omega)
    · by_cases h₃ : term j ≤ term k
      · exact common j k i h₃ (by omega) hk (by omega)
      · exact common k j i (by omega) (by omega) hj (by omega)

def polygonal18 (z : ℤ) : ℤ := 8*z^2-7*z

private lemma embed_polygon (z : ℤ) : ∃ i : ℕ, (term i:ℤ)=2*polygonal18 z+3 ∧ Odd (term i) := by
  let y := (16*z-7).natAbs
  have hab : ((y:ℕ):ℤ)=|16*z-7| := Int.natCast_natAbs _
  have hodd : (y:ℕ)%2=1 := by
    by_cases h : 0≤16*z-7
    · rw [abs_of_nonneg h] at hab; omega
    · rw [abs_of_neg (by omega)] at hab; omega
  have hy : 3≤y := by
    by_cases h : 0≤16*z-7
    · rw [abs_of_nonneg h] at hab; omega
    · rw [abs_of_neg (by omega)] at hab; omega
  let i := (y-3)/2
  have hi : 2*i+3=y := by dsimp [i]; omega
  have hsq : ((y^2:ℕ):ℤ)=(16*z-7)^2 := by push_cast; rw [hab,sq_abs]
  have hform : ((y^2:ℕ):ℤ)=16*(2*polygonal18 z+3)+1 := by rw [hsq]; unfold polygonal18; ring
  have hterm := term_square i
  rw [hi] at hterm
  have hv : (term i:ℤ)=2*polygonal18 z+3 := by omega
  exact ⟨i,hv,Nat.odd_iff.mpr (by omega)⟩

theorem odd_bridge (m : ℕ) {x y z : ℤ}
    (h : (m:ℤ)=polygonal18 x+polygonal18 y+polygonal18 z) : represented (2*m+9) := by
  obtain ⟨i,hi,hoi⟩ := embed_polygon x
  obtain ⟨j,hj,hoj⟩ := embed_polygon y
  obtain ⟨k,hk,hok⟩ := embed_polygon z
  rw [show 2*m+9=term i+term j+term k by omega]
  exact any_three_odd hoi hoj hok

theorem odd_threshold (M : ℕ) (h : ∀ m ≥ M, ∃ x y z : ℤ,
    (m:ℤ)=polygonal18 x+polygonal18 y+polygonal18 z) {n : ℕ}
    (hn : 2*M+9 ≤ n) (ho : Odd n) : represented n := by
  obtain ⟨x,y,z,hp⟩ := h ((n-9)/2) (by omega)
  have := Nat.odd_iff.mp ho
  have he : 2*((n-9)/2)+9=n := by omega
  exact he ▸ odd_bridge _ hp

#print axioms odd_bridge
#print axioms odd_threshold
end A256587Centers
