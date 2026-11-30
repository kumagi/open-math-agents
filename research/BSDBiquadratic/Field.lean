import Mathlib

/-! The explicit biquadratic number field and its two sign changes. -/

namespace BSDBiquadratic

open QuadraticAlgebra

abbrev K₀ := QuadraticAlgebra ℚ (-3) 0

instance : Fact (∀ r : ℚ, r^2 ≠ -3 + 0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

abbrev K := QuadraticAlgebra K₀ 43 0

private theorem noSquare43 (q : ℚ) : q^2 ≠ 43 := by
  intro h
  have hs : IsSquare (43:ℚ) := ⟨q, by simpa [pow_two] using h.symm⟩
  exact (show Nat.Prime 43 by decide).not_isSquare (Rat.isSquare_natCast_iff.mp hs)

instance : Fact (∀ r : K₀, r^2 ≠ 43 + 0*r) := ⟨by
  intro r h
  simp only [zero_mul, add_zero, pow_two] at h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hr hi
  have hz : r.re = 0 ∨ r.im = 0 := by
    apply mul_eq_zero.mp
    linarith
  rcases hz with hz | hz
  · rw [hz] at hr
    nlinarith [sq_nonneg r.im]
  · rw [hz] at hr
    apply noSquare43 r.re
    norm_num [pow_two] at hr ⊢
    exact hr⟩

instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := FiniteDimensional.trans ℚ K₀ K

theorem degree : Module.finrank ℚ K = 4 := by
  rw [← Module.finrank_mul_finrank ℚ K₀ K, QuadraticAlgebra.finrank_eq_two,
    QuadraticAlgebra.finrank_eq_two]

noncomputable def flip43 : K →ₐ[ℚ] K where
  toFun x := ⟨x.re,-x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> ring
  map_mul' := by intro x y; ext <;> simp <;> ring
  commutes' q := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext <;> simp

noncomputable def flipNeg3 : K →ₐ[ℚ] K where
  toFun x := ⟨star x.re,star x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> ring
  map_mul' := by intro x y; ext <;> simp <;> ring
  commutes' q := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext <;> simp

theorem flip43_involutive : Function.Involutive flip43 := by
  intro x
  ext <;> simp [flip43]

theorem flipNeg3_involutive : Function.Involutive flipNeg3 := by
  intro x
  ext <;> simp [flipNeg3]

theorem flips_commute (x : K) : flip43 (flipNeg3 x) = flipNeg3 (flip43 x) := by
  ext <;> simp [flip43, flipNeg3]

def root43 : K := ⟨0, 1⟩
def rootNeg3 : K := ⟨⟨0, 1⟩, 0⟩

theorem root43_sq : root43^2 = 43 := by
  ext <;> norm_num [root43, pow_two]

theorem rootNeg3_sq : rootNeg3^2 = -3 := by
  ext <;> norm_num [rootNeg3, pow_two]

@[simp] theorem flip43_root43 : flip43 root43 = -root43 := by ext <;> simp [flip43, root43]
@[simp] theorem flip43_rootNeg3 : flip43 rootNeg3 = rootNeg3 := by ext <;> simp [flip43, rootNeg3]
@[simp] theorem flipNeg3_root43 : flipNeg3 root43 = root43 := by ext <;> simp [flipNeg3, root43]
@[simp] theorem flipNeg3_rootNeg3 : flipNeg3 rootNeg3 = -rootNeg3 := by ext <;> simp [flipNeg3, rootNeg3]

end BSDBiquadratic

#print axioms BSDBiquadratic.degree
