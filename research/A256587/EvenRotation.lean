import OddPolygonal
import RotationGeometry

/-! Even odd-median representations from a norm-nine rotation of
three generalized 18-gonal coordinates. -/
namespace A256587Centers

private lemma sq_class (a b : ℤ) : (16*a+b)^2%32=b^2%32 := by
  rw [show (16*a+b)^2=(8*a^2+a*b)*32+b^2 by ring]
  omega

private lemma index_for_row {v : ℤ} (hv : v^2%32=9 ∨ v^2%32=17) :
    ∃ i : ℕ, (term i:ℤ)=v^2/16 := by
  let y := v.natAbs
  have h : ((y^2:ℕ):ℤ)=v^2 := by dsimp [y]; push_cast; rw [sq_abs]
  have hmod : y^2%32=9 ∨ y^2%32=17 := by omega
  have hbound : 3≤y := by by_contra! hh; interval_cases y <;> norm_num at hmod
  have hodd : y%2=1 := by
    by_contra! hh
    have hy := Nat.pow_mod y 2 2
    have h0 : y%2=0 := by omega
    rw [h0] at hy
    norm_num at hy
    omega
  let i := (y-3)/2
  have hi : 2*i+3=y := by dsimp [i]; omega
  exact ⟨i,by have ht := term_square i; rw [hi] at ht; omega⟩

private lemma row_compare {a b : ℤ} {i j : ℕ} (ha : (term i:ℤ)=a^2/16)
    (hb : (term j:ℤ)=b^2/16) (h : |a| ≤ |b|) : term i≤term j := by
  have hs : a^2≤b^2 := by
    rw [← sq_abs a,← sq_abs b,sq,sq]
    exact mul_self_le_mul_self (abs_nonneg _) h
  omega

private lemma from_rotated {e o p : ℤ} {n : ℕ}
    (he : e^2%32=9) (ho : o^2%32=17) (hp : p^2%32=17)
    (hs : e^2+o^2+p^2=16*(n:ℤ)+11) (hx : extreme e o p) : represented n := by
  obtain ⟨i,hi⟩ := index_for_row (Or.inl he)
  obtain ⟨j,hj⟩ := index_for_row (Or.inr ho)
  obtain ⟨k,hk⟩ := index_for_row (Or.inr hp)
  have hjodd : Odd (term j) := Nat.odd_iff.mpr (by omega)
  have hkodd : Odd (term k) := Nat.odd_iff.mpr (by omega)
  have hsum : n=term i+term j+term k := by omega
  rcases hx with ⟨heo,hep⟩|⟨hoe,hpe⟩
  · have h₁ := row_compare hi hj heo
    have h₂ := row_compare hi hk hep
    by_cases h : term j ≤ term k
    · exact hsum ▸ from_ordered h₁ h hjodd
    · exact (show n=term i+term k+term j by omega) ▸ from_ordered h₂ (by omega) hkodd
  · have h₁ := row_compare hj hi hoe
    have h₂ := row_compare hk hi hpe
    by_cases h : term j ≤ term k
    · exact (show n=term j+term k+term i by omega) ▸ from_ordered h h₂ hkodd
    · exact (show n=term k+term j+term i by omega) ▸ from_ordered (by omega) h₁ hjodd

private lemma row_mod (a b c x y z : ℤ) :
    (a*(16*x-7)+b*(16*y-7)+c*(16*z-7))^2%32=(-7*(a+b+c))^2%32 := by
  rw [show a*(16*x-7)+b*(16*y-7)+c*(16*z-7)=16*(a*x+b*y+c*z)+(-7*(a+b+c)) by ring,sq_class]

theorem even_bridge (m : ℕ) {x y z : ℤ} (h : (m:ℤ)=polygonal18 x+polygonal18 y+polygonal18 z) :
    represented (18*m+82) := by
  let X := 16*x-7
  let Y := 16*y-7
  let Z := 16*z-7
  have hnorm : X^2+Y^2+Z^2=32*(m:ℤ)+147 := by rw [h]; dsimp [X,Y,Z,polygonal18]; ring
  have residue (a b c : ℤ) : (a*X+b*Y+c*Z)^2%32=(-7*(a+b+c))^2%32 := row_mod a b c x y z
  have goalNorm {e o p : ℤ} (hh : e^2+o^2+p^2=9*(X^2+Y^2+Z^2)) :
      e^2+o^2+p^2=16*((18*m+82:ℕ):ℤ)+11 := by rw [hh,hnorm]; push_cast; ring
  obtain h₁|h₂|h₃ := rotation_choice X Y Z
  · apply from_rotated _ _ _ (goalNorm (by ring)) h₁
    · convert residue 2 2 1 using 1 <;> norm_num <;> ring
    · convert residue 1 (-2) 2 using 1 <;> norm_num <;> ring
    · convert residue 2 (-1) (-2) using 1 <;> norm_num <;> ring
  · apply from_rotated _ _ _ (goalNorm (by ring)) h₂
    · convert residue 2 1 2 using 1 <;> norm_num <;> ring
    · convert residue 1 2 (-2) using 1 <;> norm_num <;> ring
    · convert residue 2 (-2) (-1) using 1 <;> norm_num <;> ring
  · apply from_rotated _ _ _ (goalNorm (by ring)) h₃
    · convert residue 1 2 2 using 1 <;> norm_num <;> ring
    · convert residue 2 (-2) 1 using 1 <;> norm_num <;> ring
    · convert residue 2 1 (-2) using 1 <;> norm_num <;> ring

#print axioms even_bridge
end A256587Centers
