import Denominators

/-! Affine doubling gives an infinite-order test over any characteristic-zero field. -/

namespace BSDBiquadratic

open WeierstrassCurve

def curve : WeierstrassCurve.Affine ℚ := ⟨0,0,0,0,-2⟩

abbrev curveOver (F : Type*) [Field F] [CharZero F] : WeierstrassCurve.Affine F :=
  Affine.baseChange curve F

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def xCoord : (curveOver F).Point → F
  | .zero => 0
  | .some x _ _ => x

omit [DecidableEq F] in theorem equation_iff (x y : F) : (curveOver F).Equation x y ↔ y^2 = x^3-2 := by
  rw [Affine.equation_iff']
  simp [curve, sub_eq_add_neg]
  constructor <;> intro h <;> linear_combination h

theorem nonsingular_of_eq {x y : F} (h : y^2 = x^3-2) (hy : y ≠ 0) :
    (curveOver F).Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  refine ⟨(equation_iff x y).mpr h, Or.inr ?_⟩
  simpa [curve] using (mul_ne_zero (show (2:F) ≠ 0 by norm_num) hy)

private theorem double_some_x (q : ℚ) {y : F} (h : (curveOver F).Nonsingular (q:F) y)
    (hy : y ≠ 0) :
    xCoord (Affine.Point.some (q:F) y h + Affine.Point.some (q:F) y h) =
      (doubleAbscissa q:F) := by
  have hy' : y ≠ (curveOver F).negY (q:F) y := by
    simp [Affine.negY, curve]
    intro hneg
    apply hy
    linear_combination hneg / 2
  rw [Affine.Point.add_self_of_Y_ne hy']
  change (curveOver F).addX (q:F) (q:F) ((curveOver F).slope (q:F) (q:F) y y) = _
  rw [Affine.slope_of_Y_ne rfl hy']
  have he : y^2 = (q:F)^3-2 := (equation_iff _ _).mp h.1
  have hn : (q:F)^3-2 ≠ 0 := by
    rw [← he]
    exact pow_ne_zero _ hy
  unfold doubleAbscissa
  push_cast
  simp [Affine.addX, Affine.negY, curveOver, curve]
  rw [show y+y = 2*y by ring, div_pow, mul_pow (2:F) y, he]
  field_simp
  ring

theorem xCoord_double (P : (curveOver F).Point) (q : ℚ) (hq : 1 < padicNorm 2 q)
    (hx : xCoord P = (q : F)) : xCoord (P+P) = (doubleAbscissa q : F) := by
  cases P with
  | zero =>
    change 0 = (q:F) at hx
    have hq0 : q = 0 := by exact_mod_cast hx.symm
    rw [hq0, padicNorm.zero] at hq
    norm_num at hq
  | some x y hxyn =>
    change x = (q:F) at hx
    subst x
    have he : y^2 = (q:F)^3-2 := (equation_iff _ _).mp hxyn.1
    have hq' : (q:F)^3-2 ≠ 0 := by exact_mod_cast cubic_ne_zero q hq
    exact double_some_x q hxyn (by
      intro hy
      exact hq' (by simpa [hy] using he.symm))

theorem infinite_order_of_denominator (P : (curveOver F).Point) (q : ℚ)
    (hq : 1 < padicNorm 2 q) (hx : xCoord P = (q:F)) : ¬IsOfFinAddOrder P := by
  let f (n : ℕ) := (doubleAbscissa^[n]) q
  have hf (n : ℕ) : f (n+1) = doubleAbscissa (f n) :=
    Function.iterate_succ_apply' _ _ _
  have hg (n : ℕ) : 1 < padicNorm 2 (f n) := by
    induction n with
    | zero => exact hq
    | succ n ih => rw [hf, norm_double _ ih]; linarith
  have hstrict : StrictMono (fun n => padicNorm 2 (f n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change padicNorm 2 (f n) < padicNorm 2 (f (n+1))
    rw [hf, norm_double _ (hg n)]
    linarith [hg n]
  have hc (n : ℕ) : xCoord ((2^n : ℕ) • P) = (f n:F) := by
    induction n with
    | zero => simpa [f] using hx
    | succ n ih =>
      rw [pow_succ', mul_nsmul, two_nsmul, nsmul_add, hf]
      exact xCoord_double _ _ (hg n) ih
  have hinj : Function.Injective (fun n : ℕ => (2^n : ℕ) • P) := by
    intro i j he
    have hq' : (f i : F) = (f j:F) :=
      (hc i).symm.trans ((congrArg xCoord he).trans (hc j))
    have hf' : f i = f j := by exact_mod_cast hq'
    exact hstrict.injective (congrArg (padicNorm 2) hf')
  intro ht
  let g (n : ℕ) : Fin (addOrderOf P) := ⟨(2^n) % addOrderOf P, Nat.mod_lt _ ht.addOrderOf_pos⟩
  have hm (k : ℕ) : (k % addOrderOf P) • P = k • P := by
    conv_rhs => rw [← Nat.mod_add_div k (addOrderOf P)]
    simp [add_nsmul, mul_nsmul, addOrderOf_nsmul_eq_zero]
  have hg' : Function.Injective g := by
    intro n m hnm
    apply hinj
    simpa only [g, hm] using congrArg (fun i : Fin (addOrderOf P) =>
      (i:ℕ) • P) hnm
  let := Finite.of_injective g hg'
  exact not_finite ℕ

theorem rational_point_infinite :
    ¬IsOfFinAddOrder (Affine.Point.some (3:F) (5:F)
      (nonsingular_of_eq (by norm_num) (by norm_num))) := by
  let P : (curveOver F).Point := Affine.Point.some (3:F) (5:F)
    (nonsingular_of_eq (by norm_num) (by norm_num))
  have hd : xCoord (P+P) = ((129/100:ℚ):F) := by
    have he := double_some_x (F := F) (3:ℚ) (y := (5:F))
      (nonsingular_of_eq (by norm_num) (by norm_num)) (by norm_num)
    norm_num [doubleAbscissa] at he ⊢
    exact he
  have hnorm : 1 < padicNorm 2 (129/100) := by
    have h129 : padicNorm 2 (129:ℚ) = 1 :=
      (padicNorm.nat_eq_one_iff (p := 2) 129).mpr (by decide)
    have h25 : padicNorm 2 (25:ℚ) = 1 :=
      (padicNorm.nat_eq_one_iff (p := 2) 25).mpr (by decide)
    rw [show (100:ℚ) = 4*25 by norm_num, padicNorm.div, padicNorm.mul, h129, norm_four, h25]
    norm_num
  intro h
  exact infinite_order_of_denominator (P+P) (129/100) hnorm hd
    (by simpa [two_nsmul] using (show IsOfFinAddOrder ((2:ℕ) • P) from h.nsmul))

end BSDBiquadratic

#print axioms BSDBiquadratic.infinite_order_of_denominator
#print axioms BSDBiquadratic.rational_point_infinite
