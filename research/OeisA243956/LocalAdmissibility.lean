import Mathlib

/-! Exact forbidden classes for the four twin-prime forms at a fixed sum. -/

namespace TwinSums

open Finset

def forbidden {p : ℕ} (t : ZMod p) : Finset (ZMod p) :=
  {1, -1, t+1, t-1}

private theorem small_const_ne_zero {p k : ℕ} (hk : 0 < k) (hlt : k < p) :
    (k : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk hlt

/-- After scaling the index by six, the four forbidden classes have
cardinality two, three or four according to the sum. -/
theorem forbidden_card {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (t : ZMod p) :
    (forbidden t).card = if t = 0 then 2 else if t = 2 ∨ t = -2 then 3 else 4 := by
  have h2 : (2 : ZMod p) ≠ 0 := small_const_ne_zero (p := p) (k := 2) (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := small_const_ne_zero (p := p) (k := 4) (by decide) (by omega)
  have h1n : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  by_cases hz : t = 0
  · subst t
    have he : forbidden (0 : ZMod p) = {1, -1} := by ext x; simp [forbidden]
    rw [he, if_pos rfl, Finset.card_pair h1n]
  by_cases hp2 : t = 2
  · subst t
    have he : forbidden (2 : ZMod p) = {1, -1, 3} := by
      ext x
      have hA : (2 : ZMod p)+1 = 3 := by ring
      have hB : (2 : ZMod p)-1 = 1 := by ring
      simp [forbidden, hA, hB, or_comm, or_left_comm]
    have h13 : (1 : ZMod p) ≠ 3 := by
      intro h
      apply h2
      linear_combination -h
    have hn3 : (-1 : ZMod p) ≠ 3 := by
      intro h
      apply h4
      linear_combination -h
    rw [he, if_neg hz, if_pos (Or.inl rfl), Finset.card_insert_of_notMem (by simp [h1n,h13]),
      Finset.card_pair hn3]
  by_cases hn2 : t = -2
  · subst t
    have he : forbidden (-2 : ZMod p) = {1, -1, -3} := by
      ext x
      have hA : (-2 : ZMod p)+1 = -1 := by ring
      have hB : (-2 : ZMod p)-1 = -3 := by ring
      simp [forbidden, hA, hB]
    have h13 : (1 : ZMod p) ≠ -3 := by
      intro h
      apply h4
      linear_combination h
    have hn3 : (-1 : ZMod p) ≠ -3 := by
      intro h
      apply h2
      linear_combination h
    rw [he, if_neg hz, if_pos (Or.inr rfl), Finset.card_insert_of_notMem (by simp [h1n,h13]),
      Finset.card_pair hn3]
  have hnadd : (-1 : ZMod p) ≠ t+1 := by
    intro h
    apply hn2
    linear_combination -h
  have hnsub : (-1 : ZMod p) ≠ t-1 := by
    intro h
    apply hz
    linear_combination -h
  have hadd : (1 : ZMod p) ≠ t+1 := by
    intro h
    apply hz
    linear_combination -h
  have hsub : (1 : ZMod p) ≠ t-1 := by
    intro h
    apply hp2
    linear_combination -h
  have hpair : t+1 ≠ t-1 := by
    intro h
    apply h2
    linear_combination h
  rw [forbidden, if_neg hz, if_neg (fun h => h.elim hp2 hn2),
    Finset.card_insert_of_notMem (by simp [h1n,hadd,hsub]),
    Finset.card_insert_of_notMem (by simp [hnadd,hnsub]), Finset.card_pair hpair]

/-- The four linear forms have a simultaneous nonzero residue at every prime. -/
theorem four_forms_admissible (p : ℕ) [Fact p.Prime] (n : ZMod p) :
    ∃ x : ZMod p, 6*x-1 ≠ 0 ∧ 6*x+1 ≠ 0 ∧
      6*(n-x)-1 ≠ 0 ∧ 6*(n-x)+1 ≠ 0 := by
  have hp : p.Prime := Fact.out
  by_cases h5 : 5 ≤ p
  · have h6 : (6 : ZMod p) ≠ 0 := by
      intro h
      have h0 : ((6 : ℕ) : ZMod p) = 0 := h
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
      change p ∣ 2*3 at hd
      rcases hp.dvd_mul.mp hd with h2 | h3
      · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)) h2
      · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)) h3
    let t := 6*n
    have hcard : (forbidden t).card ≤ 4 := by rw [forbidden_card h5]; split_ifs <;> decide
    have hout : ∃ y : ZMod p, y ∉ forbidden t := by
      by_contra! h
      have he : (Finset.univ : Finset (ZMod p)) ⊆ forbidden t := fun y _ => h y
      have hk := card_le_card he
      rw [card_univ, ZMod.card] at hk
      omega
    obtain ⟨y, hy⟩ := hout
    let x := y/6
    have hxy : 6*x = y := by dsimp [x]; rw [mul_comm, div_mul_cancel₀ _ h6]
    have hy1 : y ≠ 1 := fun h => hy (by simp [forbidden, h])
    have hyn1 : y ≠ -1 := fun h => hy (by simp [forbidden, h])
    have hyP : y ≠ t+1 := fun h => hy (by simp [forbidden, h])
    have hyM : y ≠ t-1 := fun h => hy (by simp [forbidden, h])
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · rw [hxy]
      exact sub_ne_zero.mpr hy1
    · rw [hxy]
      intro h
      exact hyn1 (by linear_combination h)
    · intro h
      rw [mul_sub, hxy] at h
      exact hyM (by dsimp [t]; linear_combination -h)
    · intro h
      rw [mul_sub, hxy] at h
      exact hyP (by dsimp [t]; linear_combination -h)
  · have h23 : p = 2 ∨ p = 3 := by
      have hp2 := hp.two_le
      have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
      omega
    rcases h23 with rfl | rfl
    · have h6 : (6 : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff 6 2).mpr (by decide)
      exact ⟨0, by simp [h6]⟩
    · have h6 : (6 : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff 6 3).mpr (by decide)
      exact ⟨0, by simp [h6]⟩

end TwinSums

#print axioms TwinSums.forbidden_card
#print axioms TwinSums.four_forms_admissible
