import WordBlocks

namespace A361190

open Finset

private def trueSites {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => w i = true)

private theorem count_true {n : ℕ} (w : Fin n → Bool) :
    (trueSites w).card = (List.ofFn w).count true := by
  let v : List.Vector Bool n := ⟨List.ofFn w, by simp⟩
  have h : v.get = w := by
    funext i
    simp [v, List.Vector.get]
  have he := Fin.card_filter_univ_eq_vector_get_eq_count true v
  rw [h] at he
  exact he

/-- A length-n intermediate up/left word with k up steps is a k-element
subset of its index set. -/
theorem card_binary_words (n k : ℕ) :
    ((univ : Finset (Fin n → Bool)).filter (fun w => (List.ofFn w).count true = k)).card
      = n.choose k := by
  have hcard : (((univ : Finset (Fin n)).powersetCard k).card) = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine card_bij (fun w _ => trueSites w) ?_ ?_ ?_
  · intro w hw
    exact mem_powersetCard.mpr ⟨subset_univ _, (count_true w).trans (mem_filter.mp hw).2⟩
  · intro w _ v _ h
    funext i
    have hi : (w i = true) ↔ (v i = true) := by
      simpa [trueSites] using Iff.of_eq (congrArg (fun s : Finset (Fin n) => i ∈ s) h)
    cases hw : w i <;> cases hv : v i <;> simp_all
  · intro s hs
    let w : Fin n → Bool := fun i => decide (i ∈ s)
    have h : trueSites w = s := by ext i; simp [trueSites, w]
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, h⟩
    rw [← count_true, h]
    exact (mem_powersetCard.mp hs).2

theorem first_down (bits : List Bool) (w : List Letter) :
    stays 0 0 (bits.map bitLetter ++ Letter.down :: w) ↔
      bits.count false = 0 ∧
        stays ((bits.count true : ℤ) - 1) 2 w := by
  rw [bit_run_stays, stays]
  constructor
  · rintro ⟨_, hs, _, hw⟩
    have he : bits.count false = 0 := by exact_mod_cast (show (bits.count false : ℤ) = 0 by omega)
    exact ⟨he, by simpa [he] using hw⟩
  · rintro ⟨he, hw⟩
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · simp [he]
    · simp [allowed, he]
    · simpa [he] using hw

theorem last_run (x y : ℕ) (bits : List Bool) :
    (stays (x : ℤ) ((y : ℤ)+2) (bits.map bitLetter) ∧
      endpoint (x : ℤ) ((y : ℤ)+2) (bits.map bitLetter) = (0,0)) ↔
    x = 0 ∧ bits.count true = 0 ∧ bits.count false = y + 2 := by
  rw [← List.append_nil (bits.map bitLetter), bit_run_stays, bit_run_endpoint,
    stays, endpoint, Prod.mk.injEq]
  simp only [allowed]
  omega

end A361190

#print axioms A361190.card_binary_words
#print axioms A361190.first_down
#print axioms A361190.last_run
