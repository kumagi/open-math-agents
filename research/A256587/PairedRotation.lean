import SquareConstruction

namespace A256587PairedRotation
open A256587SquareConstruction

def entry (w y z : ℤ) := w^2+4*y^2+4*z^2

private theorem coefficients : ∀ s t y : ZMod 8, s^2+t^2=5 → s^2=1 → y^2=1 →
    2*s*t*y=4 ∧ s^2-t^2=5 := by decide

private theorem options : ∀ z : ZMod 8, z^2=1 → ∀ large : Bool,
    rootClass large (5*z)=true ∨ rootClass large (4+5*z)=true := by decide

private theorem odd_sq8 (a : ℤ) (h : Odd a) : (a:ZMod 8)^2=1 := by
  obtain ⟨k,hk⟩ := h
  have tab : ∀ k : ZMod 8, (k+k+1)^2=1 := by decide
  rw [hk]
  push_cast
  convert tab (k:ZMod 8) using 1; ring

theorem both_after_rotation (s t w y z : ℤ) (hs : Odd s) (ht : Even t)
    (h5 : (s:ZMod 8)^2+(t:ZMod 8)^2=5)
    (hw : Odd w) (hy : Odd y) (hz : Odd z) (large : Bool) :
    ∃ W Y Z : ℤ, Odd W ∧ Odd Y ∧ Odd Z ∧ rootClass large (Z:ZMod 8)=true ∧
      entry W Y Z = (s^2+t^2)^2 * entry w y z := by
  have evenT : Even (t^2) := by simpa only [pow_two] using ht.mul_right t
  have oddP : Odd (s^2+t^2) := (hs.pow.add_even evenT)
  have oddA : Odd (s^2-t^2) := hs.pow.sub_even evenT
  have evenB : Even (2*s*t) := (even_two.mul_right s).mul_right t
  have coeff := coefficients s t y h5 (odd_sq8 s hs) (odd_sq8 y hy)
  have tab := options z (odd_sq8 z hz) large
  rcases tab with direct|rotated
  · refine ⟨(s^2+t^2)*w,(s^2+t^2)*y,(s^2+t^2)*z,oddP.mul hw,oddP.mul hy,oddP.mul hz,?_,?_⟩
    · simpa only [Int.cast_mul,Int.cast_add,Int.cast_pow,h5] using direct
    · unfold entry; ring
  · refine ⟨(s^2+t^2)*w,(s^2-t^2)*y-2*s*t*z,2*s*t*y+(s^2-t^2)*z,
      oddP.mul hw,(oddA.mul hy).sub_even (evenB.mul_right z),
      (evenB.mul_right y).add_odd (oddA.mul hz),?_,?_⟩
    · simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,coeff.1,coeff.2] using rotated
    · unfold entry; ring

#print axioms both_after_rotation
end A256587PairedRotation
