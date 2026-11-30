import Mathlib

/-! A finite family of infinite-order points is independent if sign maps separate every pair. -/

namespace BSDBiquadratic

open Finset

variable {ι G : Type*} [AddCommGroup G] [DecidableEq ι]

/-- A sign map fixes the selected point, negates the rejected point, and acts by a sign on
every family member. -/
def Separates (P : ι → G) (i j : ι) (f : G →+ G) : Prop :=
  f (P i) = P i ∧ f (P j) = -P j ∧ ∀ k, f (P k) = P k ∨ f (P k) = -P k

private theorem isolate_finset (P : ι → G)
    (h : ∀ i j, i ≠ j → ∃ f : G →+ G, Separates P i j f)
    (i : ι) (s : Finset ι) (hi : i ∉ s) :
    ∃ f : G →+ G, f (P i) = ((2:ℤ)^s.card) • P i ∧
      (∀ j ∈ s, f (P j) = 0) ∧ ∀ j, ∃ c : ℤ, f (P j) = c • P j := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨AddMonoidHom.id G, by simp, by simp, fun _ => ⟨1,by simp⟩⟩
  | @insert j s hj ih =>
    have hij : i ≠ j := by intro h'; subst j; exact hi (mem_insert_self _ _)
    have hsi : i ∉ s := fun h' => hi (mem_insert_of_mem h')
    obtain ⟨f, hf, hkill, hscale⟩ := ih hsi
    obtain ⟨g, hfix, hneg, hsign⟩ := h i j hij
    let F := (AddMonoidHom.id G + g).comp f
    refine ⟨F, ?_, ?_, ?_⟩
    · change f (P i) + g (f (P i)) = _
      rw [hf, map_zsmul, hfix, card_insert_of_notMem hj, pow_succ]
      rw [← add_zsmul]
      congr 1
      ring
    · intro k hk
      change f (P k) + g (f (P k)) = 0
      rcases mem_insert.mp hk with rfl | hks
      · obtain ⟨c,hc⟩ := hscale k
        rw [hc, map_zsmul, hneg]
        simp
      · simp [hkill _ hks]
    · intro k
      obtain ⟨c,hc⟩ := hscale k
      change ∃ d : ℤ, f (P k) + g (f (P k)) = d • P k
      rw [hc, map_zsmul]
      rcases hsign k with hp | hn
      · exact ⟨c+c, by rw [hp, add_zsmul]⟩
      · exact ⟨0, by simp [hn]⟩

theorem independent_of_separating_signs [Fintype ι] (P : ι → G)
    (h : ∀ i j, i ≠ j → ∃ f : G →+ G, Separates P i j f)
    (hinf : ∀ i, ¬IsOfFinAddOrder (P i)) : LinearIndependent ℤ P := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨f, hf, he, _⟩ := isolate_finset P h i (univ.erase i) (notMem_erase _ _)
  have hh := congrArg f hc
  simp only [map_sum, map_zsmul, map_zero] at hh
  rw [Finset.sum_eq_single i] at hh
  · rw [hf,smul_smul] at hh
    by_contra hn
    exact hinf i (isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ⟨_, mul_ne_zero hn (pow_ne_zero _ (by decide)), hh⟩)
  · intro j _ hji
    simp [he j (mem_erase.mpr ⟨hji,mem_univ _⟩)]
  · simp

end BSDBiquadratic

#print axioms BSDBiquadratic.independent_of_separating_signs
