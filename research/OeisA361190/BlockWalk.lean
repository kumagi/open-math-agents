import PathCounts

namespace A361190

open Finset

/-- Exact endpoint equations in the post-down-step coordinates. -/
def transition (x y : Site) (b : List Bool) : Prop :=
  x.1 + b.count true = y.1 + 1 ∧ y.2 + b.count false = x.2 + 2

theorem count_bool_length (b : List Bool) : b.count true + b.count false = b.length := by
  induction b with
  | nil => rfl
  | cons a b ih => cases a <;> simp <;> omega

theorem transition_unique {x y z : Site} {b : List Bool} (hy : transition x y b)
    (hz : transition x z b) : y = z := by
  apply Prod.ext
  · exact Nat.add_right_cancel (hy.1.symm.trans hz.1)
  · exact Nat.add_right_cancel (hy.2.trans hz.2.symm)

/-- The array representation of an intermediate word and its list representation
have the same subsets of up steps. -/
noncomputable def blockWordEquiv (x y : Site) :
    BlockWords x y ≃ {b : List Bool // transition x y b} := by
  by_cases h : x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2
  · rw [BlockWords, if_pos h]
    let u := y.1+1-x.1
    let l := x.2+2-y.2
    change {w : Fin (u+l) → Bool // (List.ofFn w).count true = u} ≃ _
    let f (w : {w : Fin (u+l) → Bool // (List.ofFn w).count true = u}) :
        {b : List Bool // transition x y b} :=
      ⟨List.ofFn w.1, by
        have hlen : (List.ofFn w.1).length = u+l := List.length_ofFn
        have hc := count_bool_length (List.ofFn w.1)
        have hu := w.2
        unfold transition
        dsimp [u,l] at *
        omega⟩
    apply Equiv.ofBijective f
    constructor
    · intro w v he
      have he' : List.ofFn w.1 = List.ofFn v.1 := congrArg Subtype.val he
      apply Subtype.ext
      funext i
      have hlen : i.val < (List.ofFn w.1).length := by simp
      have hlen' : i.val < (List.ofFn v.1).length := by simp
      have hget : (List.ofFn w.1)[i.val] = (List.ofFn v.1)[i.val] :=
        List.getElem_of_eq he' hlen
      simpa using hget
    · rintro ⟨b,hb⟩
      have hlen : b.length = u+l := by
        have hh := count_bool_length b
        obtain ⟨hu,hl⟩ := hb
        dsimp [u,l]
        omega
      let vector : List.Vector Bool (u+l) := ⟨b,hlen⟩
      have hlist : List.ofFn vector.get = b := by
        simpa [vector] using congrArg List.Vector.toList (List.Vector.ofFn_get vector)
      refine ⟨⟨vector.get, ?_⟩, Subtype.ext hlist⟩
      rw [hlist]
      have hu := hb.1
      dsimp [u]
      omega
  · rw [BlockWords, if_neg h]
    haveI : IsEmpty {b : List Bool // transition x y b} :=
      ⟨fun b => h ⟨by have := b.2.1; omega, by have := b.2.2; omega⟩⟩
    exact Equiv.equivOfIsEmpty _ _

def legalWalk (x y : Site) : List (List Bool) → Prop
  | [] => x = y
  | b :: bs => ∃ z, transition x z b ∧ legalWalk z y bs

theorem legalWalk_support {x y : Site} {bs : List (List Bool)} (h : legalWalk x y bs) :
    x.1 ≤ y.1 + bs.length ∧ y.2 ≤ x.2 + 2*bs.length := by
  induction bs generalizing x y with
  | nil =>
    change x = y at h
    subst y
    simp
  | cons b bs ih =>
    obtain ⟨z,hz,h⟩ := h
    obtain ⟨h₁,h₂⟩ := ih h
    obtain ⟨hu,hl⟩ := hz
    simp only [List.length_cons]
    omega

/-- Removing the finite-box indices gives an equivalent list of legal blocks. -/
noncomputable def pathWordEquiv :
    (n : ℕ) → (x y : Site) → PathWords n x y ≃
      {bs : List (List Bool) // bs.length = n ∧ legalWalk x y bs}
  | 0, x, y => by
    by_cases h : x = y
    · rw [PathWords, if_pos h]
      apply Equiv.ofBijective (fun _ => ⟨[], rfl, h⟩)
      exact ⟨fun a b _ => Subsingleton.elim a b, fun ⟨bs, hlen, _⟩ =>
        ⟨PUnit.unit, Subtype.ext (List.length_eq_zero_iff.mp hlen).symm⟩⟩
    · rw [PathWords, if_neg h]
      haveI : IsEmpty {bs : List (List Bool) // bs.length = 0 ∧ legalWalk x y bs} := by
        refine ⟨fun ⟨bs,hlen,hw⟩ => ?_⟩
        rw [List.length_eq_zero_iff.mp hlen] at hw
        exact h hw
      exact Equiv.equivOfIsEmpty _ _
  | n+1, x, y => by
    rw [PathWords]
    let f (w : (z : ↥(box (y.1+n+1) (x.2+3))) ×
        (BlockWords x z × PathWords n z y)) :
        {bs : List (List Bool) // bs.length = n+1 ∧ legalWalk x y bs} :=
      let b := blockWordEquiv x w.1 w.2.1
      let tail := pathWordEquiv n w.1 y w.2.2
      ⟨b.1 :: tail.1, by simp [tail.2.1], ⟨w.1, b.2, tail.2.2⟩⟩
    apply Equiv.ofBijective f
    constructor
    · rintro ⟨⟨z,hz⟩, b, tail⟩ ⟨⟨z',hz'⟩, b', tail'⟩ he
      have hj := congrArg Subtype.val he
      change (blockWordEquiv x z b).1 :: (pathWordEquiv n z y tail).1 =
        (blockWordEquiv x z' b').1 :: (pathWordEquiv n z' y tail').1 at hj
      obtain ⟨hb, ht⟩ := List.cons.inj hj
      have hm := (blockWordEquiv x z' b').2
      rw [← hb] at hm
      obtain rfl := transition_unique (blockWordEquiv x z b).2 hm
      obtain rfl := (blockWordEquiv x z).injective (Subtype.ext hb)
      obtain rfl := (pathWordEquiv n z y).injective (Subtype.ext ht)
      rfl
    · rintro ⟨word, hlen, hw⟩
      cases word with
      | nil => simp at hlen
      | cons b bs =>
        obtain ⟨z,hz,ht⟩ := hw
        have hlen' : bs.length = n := Nat.succ.inj hlen
        have hz₁ : z.1 ≤ y.1+n := by simpa [hlen'] using (legalWalk_support ht).1
        have hz₂ : z.2 ≤ x.2+2 := by have := hz.2; omega
        have hzbox : z ∈ box (y.1+n+1) (x.2+3) :=
          mem_box.mpr ⟨by omega, by omega⟩
        refine ⟨⟨⟨z,hzbox⟩, (blockWordEquiv x z).symm ⟨b,hz⟩,
          (pathWordEquiv n z y).symm ⟨bs,hlen',ht⟩⟩, ?_⟩
        apply Subtype.ext
        simp [f]

end A361190

#print axioms A361190.blockWordEquiv
#print axioms A361190.pathWordEquiv
