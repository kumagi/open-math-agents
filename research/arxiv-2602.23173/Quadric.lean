import Mathlib

/-!
# The Fermat quadric over the field of 17 elements

Finite calculations supporting a counterexample to the literal hypotheses of
Aldi–Peruničić, arXiv:2602.23173v1, Conjecture 3.1. The mathematical link
between the trace and the Milnor sectors is explained in the accompanying note.
-/

namespace OMA.BerglundHubschQuadric

open scoped BigOperators


local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The canonical chart with first nonzero coordinate equal to one and a tail
of length `d`, on which the equation is `1 + ∑ xᵢ² = 0`. -/
def chartCount (d : ℕ) : ℕ :=
  ∑ x : Fin d → ZMod 17, if 1 + ∑ i, x i ^ 2 = 0 then 1 else 0

/-- The four charts of the projective quadric are indexed by their tail lengths. -/
theorem chart_counts :
    chartCount 0 = 0 ∧ chartCount 1 = 2 ∧ chartCount 2 = 16 ∧ chartCount 3 = 306 := by
  decide +kernel

theorem point_count : (∑ d : Fin 4, chartCount d.val) = 324 := by
  rw [Fin.sum_univ_four]
  rcases chart_counts with ⟨h₀, h₁, h₂, h₃⟩
  have hd₀ : (0 : Fin 4).val = 0 := rfl
  have hd₁ : (1 : Fin 4).val = 1 := rfl
  have hd₂ : (2 : Fin 4).val = 2 := rfl
  have hd₃ : (3 : Fin 4).val = 3 := rfl
  simp only [hd₀, hd₁, hd₂, hd₃, h₀, h₁, h₂, h₃]

/-- A diagonal sector of the Fermat quadric has exponents `0` or `1`;
its Milnor volume form uses exactly the coordinates fixed by `λ`. -/
theorem diagonal_sector_labels (γ sector : Fin 4 → ZMod 2)
    (hSector : sector = 0 ∨ sector = 1)
    (hγ : ∀ i, γ i = if sector i = 0 then 1 else 0) :
    (γ = 1 ∧ sector = 0) ∨ (γ = 0 ∧ sector = 1) := by
  rcases hSector with rfl | rfl
  · left
    exact ⟨funext fun i => by simpa using hγ i, rfl⟩
  · right
    exact ⟨funext fun i => by simpa using hγ i, rfl⟩

/-- The four partial derivatives vanish together only at the origin. -/
theorem gradient_zero (x : Fin 4 → ZMod 17) (h : ∀ i, 2 * x i = 0) : x = 0 := by
  funext i
  exact (mul_eq_zero.mp (h i)).resolve_left (by decide)

/-- The integer charges of the two surviving sectors are both two.
In Eq. (2.3) their Frobenius factors therefore both contain a factor of 17.
The residues of the gamma factors can be arbitrary in this comparison. -/
theorem trace_residue (gammaUntwisted gammaTwisted : ZMod 17) :
    17 * gammaUntwisted + 17 * gammaTwisted = 0 := by
  have h : (17 : ZMod 17) = 0 := by decide
  simp [h]

theorem point_count_ne_trace (gammaUntwisted gammaTwisted : ZMod 17) :
    ((∑ d : Fin 4, chartCount d.val : ℕ) : ZMod 17) ≠
      17 * gammaUntwisted + 17 * gammaTwisted := by
  rw [point_count, trace_residue]
  decide

#print axioms point_count
#print axioms point_count_ne_trace

end OMA.BerglundHubschQuadric
