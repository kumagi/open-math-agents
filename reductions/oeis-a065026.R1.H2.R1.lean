import OMAReductions.R_oeis_a065026_R1

/-!
An additive test for the odd product obstruction in A065026.
Count all subset sums and products to bound a(i) by 2^i directly
from the greedy definition. Only terms dividing the proposed gap
can contribute. The index 1 contributes nothing since a(1) = 1.
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a065026_R1_H2_R1

open OMA.S_oeis_a065026 Finset

/-- A growth estimate on consecutive even-indexed terms. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → 2 * a (2*k) ≤ a (2*k+2)

/-- An additive bound on earlier divisor indices. The dummy index i
in the range denotes the term with index i+1. -/
def H2 : Prop :=
  ∀ n : ℕ, 17 < n → Odd n →
    let D := a (n-1) + a (n-2) + 2 * a (n-3)
    2 * (∑ i ∈ range (n-1), if i ≠ 0 ∧ a (i+1) ∣ D then i+1 else 0) ≤ n+1

theorem append (m : ℕ) : terms (m+1) = terms m ++ [a (m+1)] := by
  cases m with
  | zero => simp [a,terms]
  | succ k => simp [a,terms]

theorem len (m : ℕ) : (terms m).length = m := by
  induction m with
  | zero => simp [terms]
  | succ m ih => rw [append, List.length_append, ih]; rfl

/-- A finite union of two images contains every integer strictly below
the least missing positive value, including zero via the empty sum. -/
theorem greedy (s : Finset ℕ) :
    let U := {m : ℕ | 0 < m ∧ ¬ Reachable s m}
    0 < sInf U ∧ ¬ Reachable s (sInf U) ∧ sInf U ≤ 2^s.card * 2 := by
  intro U
  let S := s.powerset.image (fun t => ∑ x ∈ t, x)
  let P := s.powerset.image (fun t => ∏ x ∈ t, x)
  have incl {x : ℕ} (h : Reachable s x) : x ∈ S ∪ P := by
    obtain ⟨t,sub,_,hs|hp⟩ := h
    · exact mem_union_left _ (mem_image.mpr ⟨t,mem_powerset.mpr sub,hs⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨t,mem_powerset.mpr sub,hp⟩)
  have z : 0 ∈ S ∪ P :=
    mem_union_left _ (mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),sum_empty⟩)
  have ex : U.Nonempty := by
    let b := (S ∪ P).max' ⟨0,z⟩
    exact ⟨b+1, Nat.succ_pos _, fun h =>
      (Nat.not_succ_le_self b) (le_max' _ _ (incl h))⟩
  obtain ⟨pos,miss⟩ := Nat.sInf_mem ex
  refine ⟨pos,miss,?_⟩
  have sub : range (sInf U) ⊆ S ∪ P := by
    intro x hx
    by_cases h : x = 0
    · exact h.symm ▸ z
    apply incl
    by_contra bad
    exact (mem_range.mp hx).not_ge (Nat.sInf_le (show x ∈ U from ⟨by omega,bad⟩))
  have hs : S.card ≤ 2^s.card := card_image_le.trans_eq (card_powerset s)
  have hp : P.card ≤ 2^s.card := card_image_le.trans_eq (card_powerset s)
  have h := (card_le_card sub).trans (card_union_le S P)
  rw [card_range] at h
  omega

theorem bounds (i : ℕ) : 0 < a (i+1) ∧ a (i+1) ≤ 2^(i+1) := by
  cases i with
  | zero => simp [a,terms]
  | succ j =>
    have h := greedy (terms (j+1)).toFinset
    have le := (List.toFinset_card_le (terms (j+1))).trans_eq (len (j+1))
    have top := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have eq : a (j+1+1) = sInf {m : ℕ | 0 < m ∧ ¬ Reachable (terms (j+1)).toFinset m} := by
      simp [a, terms]
    rw [eq, pow_succ]
    exact ⟨h.1,h.2.2.trans (Nat.mul_le_mul_right 2 top)⟩

theorem two : 2 ≤ a 2 := by
  have h := greedy (terms 1).toFinset
  let U := {m : ℕ | 0 < m ∧ ¬ Reachable (terms 1).toFinset m}
  have one : Reachable (terms 1).toFinset 1 :=
    ⟨{1},by simp [terms],singleton_nonempty _,Or.inl (by simp)⟩
  have low : 0 < sInf U := h.1
  have ne : sInf U ≠ 1 := fun e => h.2.1 (e.symm ▸ one)
  change 2 ≤ sInf U
  omega

/-- Erase the newest term when present. Counting indices rather than
distinct values avoids any injectivity assumption on the sequence. -/
theorem product_bound (D m : ℕ) (t : Finset ℕ) (ht : t ⊆ (terms m).toFinset)
    (hd : ∀ x ∈ t, x ∣ D) :
    (∏ x ∈ t,x) ≤ 2 ^ (∑ i ∈ range m, if i ≠ 0 ∧ a (i+1) ∣ D then i+1 else 0) := by
  induction m generalizing t with
  | zero =>
    have hz : t = ∅ := by simpa [terms] using ht
    simp [hz]
  | succ m ih =>
    rw [sum_range_succ,pow_add]
    have sub : t.erase (a (m+1)) ⊆ (terms m).toFinset := by
      intro x hx
      obtain ⟨ne,xt⟩ := mem_erase.mp hx
      have hh := ht xt
      rw [append] at hh
      simpa [ne] using hh
    have prev := ih _ sub (fun x hx => hd x (mem_erase.mp hx).2)
    by_cases last : a (m+1) ∈ t
    · rw [← Finset.insert_erase last,prod_insert (notMem_erase _ _),mul_comm]
      apply Nat.mul_le_mul prev
      by_cases mid : m = 0
      · subst m
        simp [a,terms]
      · rw [if_pos ⟨mid, hd _ last⟩]
        exact (bounds m).2
    · rw [erase_eq_of_notMem last] at prev
      exact prev.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem lower (grow : H1) (k : ℕ) (hk : 1 ≤ k) : 2^k ≤ a (2*k) := by
  induction k,hk using Nat.le_induction with
  | base => simpa using two
  | succ k hk ih =>
    rw [pow_succ, mul_comm (2^k), Nat.mul_succ]
    exact (Nat.mul_le_mul_left 2 ih).trans (grow k hk)

theorem main : H1 → H2 → OMA.R_oeis_a065026_R1.H2 := by
  intro grow mass n hn odd t sub _ eq
  let D := a (n-1) + a (n-2) + 2 * a (n-3)
  change (∏ x ∈ t,x) = D at eq
  have bound := product_bound D (n-1) t sub (by
    intro x hx
    rw [← eq]
    exact dvd_prod_of_mem (fun z : ℕ => z) hx)
  rw [eq] at bound
  have weight := mass n hn odd
  change 2 * (∑ i ∈ range (n-1), if i ≠ 0 ∧ a (i+1) ∣ D then i+1 else 0) ≤ n+1 at weight
  let k : ℕ := (n-3)/2
  have idx : n = 2*k+3 := by
    obtain ⟨b,hb⟩ := odd
    unfold k
    omega
  have up : D ≤ 2^(k+2) :=
    bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have p := lower grow k (by omega)
  have q := lower grow (k+1) (by omega)
  have r := (bounds (2*k)).1
  unfold D at up
  rw [show n-1 = 2*(k+1) by omega, show n-2 = 2*k+1 by omega,
      show n-3 = 2*k by omega, show 2^(k+2) = (2:ℕ)^k*4 by ring] at up
  rw [pow_succ] at q
  omega

end OMA.R_oeis_a065026_R1_H2_R1
