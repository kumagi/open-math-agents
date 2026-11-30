import Mathlib

/-! Independent sign characters separate integer relations on four points. -/

namespace BSDBiquadratic

private def s₁ : Fin 4 → ℤ := ![1,-1,1,-1]
private def s₂ : Fin 4 → ℤ := ![1,1,-1,-1]

private def isolate {G : Type*} [AddCommGroup G] (σ τ : G →+ G) (j : Fin 4) : G →+ G :=
  (AddMonoidHom.id G + s₂ j • τ).comp (AddMonoidHom.id G + s₁ j • σ)

private theorem isolate_apply {G : Type*} [AddCommGroup G] {P : Fin 4 → G}
    {σ τ : G →+ G} (hσ : ∀ i, σ (P i) = s₁ i • P i)
    (hτ : ∀ i, τ (P i) = s₂ i • P i) (i j : Fin 4) :
    isolate σ τ j (P i) = if i = j then (4:ℤ) • P i else 0 := by
  simp only [isolate, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.id_apply,
    AddMonoidHom.zsmul_apply, map_add, map_zsmul, hσ, hτ]
  fin_cases i <;> fin_cases j <;> simp [s₁, s₂] <;> abel

theorem independent_of_signs {G : Type*} [AddCommGroup G] {P : Fin 4 → G}
    {σ τ : G →+ G}
    (hσ₀ : σ (P 0) = P 0) (hσ₁ : σ (P 1) = -P 1)
    (hσ₂ : σ (P 2) = P 2) (hσ₃ : σ (P 3) = -P 3)
    (hτ₀ : τ (P 0) = P 0) (hτ₁ : τ (P 1) = P 1)
    (hτ₂ : τ (P 2) = -P 2) (hτ₃ : τ (P 3) = -P 3)
    (hn : ∀ i, ¬IsOfFinAddOrder (P i)) : LinearIndependent ℤ P := by
  have hσ (i : Fin 4) : σ (P i) = s₁ i • P i := by
    fin_cases i <;> simp [s₁, hσ₀, hσ₁, hσ₂, hσ₃]
  have hτ (i : Fin 4) : τ (P i) = s₂ i • P i := by
    fin_cases i <;> simp [s₂, hτ₀, hτ₁, hτ₂, hτ₃]
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have he := congrArg (isolate σ τ j) hc
  simp only [map_sum, map_zsmul, map_zero, isolate_apply hσ hτ] at he
  rw [Finset.sum_eq_single j] at he
  · simp only [if_true, smul_smul] at he
    by_contra hne
    exact hn j (isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ⟨c j * 4, mul_ne_zero hne (by decide), he⟩)
  · intro i _ hij
    simp [hij]
  · simp

end BSDBiquadratic

#print axioms BSDBiquadratic.independent_of_signs
