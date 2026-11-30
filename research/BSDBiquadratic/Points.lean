import Characters
import Field
import Geometry

/-! Four independent points on y²=x³−2 over Q(√43,√−3). -/

namespace BSDBiquadratic

open WeierstrassCurve

noncomputable section

local instance : DecidableEq K := Classical.decEq K

private theorem root43_ne : root43 ≠ 0 := by
  intro h
  have he := root43_sq
  norm_num [h] at he

private theorem rootNeg3_ne : rootNeg3 ≠ 0 := by
  intro h
  have he := rootNeg3_sq
  norm_num [h] at he

def P₀ : (curveOver K).Point :=
  .some 3 5 (nonsingular_of_eq (by norm_num) (by norm_num))

def P₁ : (curveOver K).Point :=
  .some ((171:K)/4) (341*root43/8) (nonsingular_of_eq (by
    calc
      (341*root43/8)^2 = ((341:K)/8)^2*root43^2 := by ring
      _ = ((171:K)/4)^3-2 := by rw [root43_sq]; norm_num)
    (div_ne_zero (mul_ne_zero (by norm_num) root43_ne) (by norm_num)))

def P₂ : (curveOver K).Point :=
  .some ((5:K)/4) (rootNeg3/8) (nonsingular_of_eq (by
    rw [div_pow, rootNeg3_sq]
    norm_num) (div_ne_zero rootNeg3_ne (by norm_num)))

def P₃ : (curveOver K).Point :=
  .some ((-1:K)/4) (root43*rootNeg3/8) (nonsingular_of_eq (by
    rw [div_pow, mul_pow, root43_sq, rootNeg3_sq]
    norm_num) (div_ne_zero (mul_ne_zero root43_ne rootNeg3_ne) (by norm_num)))

def points : Fin 4 → (curveOver K).Point := ![P₀,P₁,P₂,P₃]

private theorem P₁_infinite : ¬IsOfFinAddOrder P₁ := by
  apply infinite_order_of_denominator _ ((171:ℚ)/4)
  · rw [show (171:ℚ) = ((171:ℤ):ℚ) by norm_num, norm_odd_div_four 171 (by decide)]
    norm_num
  · simp [xCoord,P₁]

private theorem P₂_infinite : ¬IsOfFinAddOrder P₂ := by
  apply infinite_order_of_denominator _ ((5:ℚ)/4)
  · rw [show (5:ℚ) = ((5:ℤ):ℚ) by norm_num, norm_odd_div_four 5 (by decide)]
    norm_num
  · simp [xCoord,P₂]

private theorem P₃_infinite : ¬IsOfFinAddOrder P₃ := by
  apply infinite_order_of_denominator _ ((-1:ℚ)/4)
  · rw [show (-1:ℚ) = ((-1:ℤ):ℚ) by norm_num, norm_odd_div_four (-1) (by decide)]
    norm_num
  · simp [xCoord,P₃]

def sign43 : (curveOver K).Point →+ (curveOver K).Point :=
  Affine.Point.map (W' := curve) flip43

def signNeg3 : (curveOver K).Point →+ (curveOver K).Point :=
  Affine.Point.map (W' := curve) flipNeg3

private theorem sigma_0 : sign43 P₀ = P₀ := by
  unfold sign43 P₀
  rw [Affine.Point.map_some]
  simp [map_ofNat]

private theorem sigma_1 : sign43 P₁ = -P₁ := by
  unfold sign43 P₁
  rw [Affine.Point.map_some, Affine.Point.neg_some]
  simp [map_ofNat, Affine.negY, curve, neg_div]
  rfl

private theorem sigma_2 : sign43 P₂ = P₂ := by
  unfold sign43 P₂
  rw [Affine.Point.map_some]
  simp [map_ofNat]

private theorem sigma_3 : sign43 P₃ = -P₃ := by
  unfold sign43 P₃
  rw [Affine.Point.map_some, Affine.Point.neg_some]
  simp [map_ofNat, Affine.negY, curve, neg_div]
  rfl

private theorem tau_0 : signNeg3 P₀ = P₀ := by
  unfold signNeg3 P₀
  rw [Affine.Point.map_some]
  simp [map_ofNat]

private theorem tau_1 : signNeg3 P₁ = P₁ := by
  unfold signNeg3 P₁
  rw [Affine.Point.map_some]
  simp [map_ofNat]

private theorem tau_2 : signNeg3 P₂ = -P₂ := by
  unfold signNeg3 P₂
  rw [Affine.Point.map_some, Affine.Point.neg_some]
  simp [map_ofNat, Affine.negY, curve, neg_div]
  rfl

private theorem tau_3 : signNeg3 P₃ = -P₃ := by
  unfold signNeg3 P₃
  rw [Affine.Point.map_some, Affine.Point.neg_some]
  simp [map_ofNat, Affine.negY, curve, neg_div]
  rfl

theorem points_independent : LinearIndependent ℤ points := by
  apply independent_of_signs (σ := sign43) (τ := signNeg3)
  · exact sigma_0
  · exact sigma_1
  · exact sigma_2
  · exact sigma_3
  · exact tau_0
  · exact tau_1
  · exact tau_2
  · exact tau_3
  · intro i
    fin_cases i
    · exact rational_point_infinite
    · exact P₁_infinite
    · exact P₂_infinite
    · exact P₃_infinite

theorem independent_up_to_four (n : ℕ) (h : n ≤ 4) :
    ∃ P : Fin n → (curveOver K).Point, LinearIndependent ℤ P :=
  ⟨points ∘ Fin.castLE h, points_independent.comp (Fin.castLE h) (Fin.castLE_injective h)⟩

instance : (curveOver K).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  norm_num [curveOver, curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

end

end BSDBiquadratic

#print axioms BSDBiquadratic.points_independent
#print axioms BSDBiquadratic.independent_up_to_four
