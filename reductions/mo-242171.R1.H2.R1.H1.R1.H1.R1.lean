import OMAReductions.R_mo_242171_R1_H2_R1_H1_R1

-- Credit: @kumagi

/-! Separate the finite tournament classification from the orderability
of compatible families at the fixed representatives. The original
six-label formulation in the ancestor by @GooDgRaF is preserved.
Classification neither mentions nor constrains the family of Boolean
rows; orderability need not handle an arbitrary tournament or its
components. The main proof is just the permutation transport. -/

namespace OMA.R_mo_242171_R1_H2_R1_H1_R1_H1_R1

/-- Classify the nontransitive six-label tournaments with strong components
of cardinality at most four into the eight fixed representatives. -/
def H1 : Prop :=
  let T := fun (d : Nat) (i j : Fin 6) =>
    if i < j then d.testBit (i.val * (11-i.val)/2 + j.val-i.val-1)
    else if j < i then !d.testBit (j.val * (11-j.val)/2 + i.val-j.val-1)
    else false
  ∀ (D : Fin 6 → Fin 6 → Prop),
    (∀ i j, i ≠ j → (D i j ↔ ¬ D j i)) →
    (∃ a b c : Fin 6, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D a b ∧ D b c ∧ D c a) →
    (let R := fun i j : Fin 6 => i ≠ j ∧ D i j
     ∀ i : Fin 6, {j | Relation.ReflTransGen R i j ∧ Relation.ReflTransGen R j i}.ncard ≤ 4) →
    ∃ d : Nat, d ∈ ([2,4,5,9,11,19,23,87] : List Nat) ∧
      ∃ e : Fin 6 ≃ Fin 6, ∀ i j, i ≠ j →
        (T d i j = true ↔ D (e i) (e j))

/-- For each fixed representative, order the labels for every compatible
family. No arbitrary tournament classification remains. -/
def H2 : Prop :=
  let T := fun (d : Nat) (i j : Fin 6) =>
    if i < j then d.testBit (i.val * (11-i.val)/2 + j.val-i.val-1)
    else if j < i then !d.testBit (j.val * (11-j.val)/2 + i.val-j.val-1)
    else false
  ∀ d : Nat, d ∈ ([2,4,5,9,11,19,23,87] : List Nat) →
    ∀ (F : Set (Fin 6 → Bool)),
      (∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
        r i = true → s i = false → r j = false → s j = true →
        r k = true → s k = false → r l = false → s l = true →
        (T d i j = true ↔ T d k l = true)) →
      ∃ e : Fin 6 ≃ Fin 6, ∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
        r i = true → s i = false → r j = false → s j = true →
        r k = true → s k = false → r l = false → s l = true →
        (e i < e j ↔ e k < e l)

theorem main : H1 → H2 → OMA.R_mo_242171_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 F D anti hF tri hsmall
  obtain ⟨d,hd,e,he⟩ := h1 D anti tri hsmall
  let T := fun (d : Nat) (i j : Fin 6) =>
    if i < j then d.testBit (i.val * (11-i.val)/2 + j.val-i.val-1)
    else if j < i then !d.testBit (j.val * (11-j.val)/2 + i.val-j.val-1)
    else false
  have hrel : ∀ i j, i ≠ j → (T d i j = true ↔ D (e i) (e j)) := he
  let F' : Set (Fin 6 → Bool) := {r | (fun i => r (e.symm i)) ∈ F}
  have hF' : ∀ r ∈ F', ∀ s ∈ F', ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (T d i j = true ↔ T d k l = true) := by
    intro r hr s hs i j k l hi1 hi2 hj1 hj2 hk1 hk2 hl1 hl2
    have hij : i ≠ j := by intro eq; subst j; simp_all
    have hkl : k ≠ l := by intro eq; subst l; simp_all
    rw [hrel i j hij,hrel k l hkl]
    apply hF (fun i => r (e.symm i)) hr (fun i => s (e.symm i)) hs (e i) (e j) (e k) (e l)
    all_goals simpa
  obtain ⟨p,hp⟩ := h2 d hd F' hF'
  refine ⟨e.symm.trans p,?_⟩
  intro r hr s hs i j k l hi1 hi2 hj1 hj2 hk1 hk2 hl1 hl2
  have hr' : (fun i => r (e i)) ∈ F' := by simpa [F'] using hr
  have hs' : (fun i => s (e i)) ∈ F' := by simpa [F'] using hs
  apply hp (fun i => r (e i)) hr' (fun i => s (e i)) hs' (e.symm i) (e.symm j) (e.symm k) (e.symm l)
  all_goals simpa

end OMA.R_mo_242171_R1_H2_R1_H1_R1_H1_R1

