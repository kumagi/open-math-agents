import OMAStatements.S_arxiv_2601_03437

namespace OMA.S_arxiv_2601_03437

private def badWord : Word := [(1, 0), (0, 2)]
private def bad : Operator := some badWord

private def permLetter {n : ℕ} (k : ℕ) (g : ℕ × ℕ) (w : Equiv.Perm (Fin n)) :
    Option (Equiv.Perm (Fin n)) :=
  (actLetter k g (w, 0)).map Prod.fst

private theorem forget_letter {n : ℕ} (k : ℕ) (g : ℕ × ℕ)
    (w : Equiv.Perm (Fin n)) (q : Fin n → ℕ) :
    (actLetter k g (w, q)).map Prod.fst = permLetter k g w := by
  simp only [permLetter, actLetter]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

private theorem forget_pair {n : ℕ} (k : ℕ) (g h : ℕ × ℕ) (s : State n) :
    (act k (some [g,h]) s).map Prod.fst = (permLetter k h s.1).bind (permLetter k g) := by
  rcases s with ⟨w, q⟩
  change ((actLetter k h (w, q)).bind (actLetter k g)).map Prod.fst = _
  rw [← forget_letter k h w q]
  cases actLetter k h (w, q) with
  | none => rfl
  | some next =>
    rcases next with ⟨v, r⟩
    exact forget_letter k g v r

private theorem semantic_zero : Equivalent 3 bad none := by
  have finite : ∀ (k : Fin 3) (w : Equiv.Perm (Fin 3)), 0 < k.val →
      (permLetter k.val (0,2) w).bind (permLetter k.val (1,0)) = none := by
    decide +kernel
  intro k hk hn s
  have h := finite ⟨k, hn⟩ s.1 hk
  change act k (some [(1,0),(0,2)]) s = none
  have hnone := (forget_pair k (1,0) (0,2) s).trans h
  cases hact : act k (some [(1,0),(0,2)]) s with
  | none => rfl
  | some next => simp [hact] at hnone

private theorem transform_len (m shift : ℕ) (h v : Bool) (f : ℕ → ℕ) (w : Word) :
    (transform m shift h v f w).length = w.length := by
  cases v <;> simp [transform]

private theorem no_large_support {m : ℕ} (hm : 4 ≤ m) (f : ℕ → ℕ)
    (mono : StrictMonoOn f (Set.Iio m)) (bounds : ∀ i < m, f i < 3) : False := by
  have e₀ : 0 ∈ Set.Iio m := by exact Nat.lt_of_lt_of_le (by decide) hm
  have e₁ : 1 ∈ Set.Iio m := by exact Nat.lt_of_lt_of_le (by decide) hm
  have e₂ : 2 ∈ Set.Iio m := by exact Nat.lt_of_lt_of_le (by decide) hm
  have e₃ : 3 ∈ Set.Iio m := by exact Nat.lt_of_lt_of_le (by decide) hm
  have h₀ := mono e₀ e₁ (show (0 : ℕ) < 1 by decide)
  have h₁ := mono e₁ e₂ (show (1 : ℕ) < 2 by decide)
  have h₂ := mono e₂ e₃ (show (2 : ℕ) < 3 by decide)
  have h₃ := bounds 3 e₃
  omega

private theorem context_length {z : Word} {P Q : Word}
    (h : inContext P Q (some z) = bad) :
    P.length + z.length + Q.length = 2 := by
  have e : P ++ z ++ Q = badWord := Option.some.inj h
  simpa [badWord, add_assoc] using congrArg List.length e

private theorem context_of_pair {z : Word} {P Q : Word}
    (hl : z.length = 2) (h : inContext P Q (some z) = bad) : z = badWord := by
  have hlen := context_length h
  have hP : P.length = 0 := by omega
  have hQ : Q.length = 0 := by omega
  obtain rfl := List.length_eq_zero_iff.mp hP
  obtain rfl := List.length_eq_zero_iff.mp hQ
  simpa [inContext, bad] using h

private theorem same_endpoint_excluded (m shift : ℕ) (h v : Bool) (f : ℕ → ℕ)
    (a b c : ℕ) (P Q : Word) :
    inContext P Q (some (transform m shift h v f [(a,b),(a,c)])) ≠ bad := by
  intro equality
  have exact := context_of_pair (by rw [transform_len]; rfl) equality
  cases h <;> cases v <;> simp [transform, badWord] at exact <;> omega

private theorem relation_left_excluded {m l r} (base : BaseRelation m l r)
    (shift : ℕ) (h v : Bool) (f : ℕ → ℕ) (mono : StrictMonoOn f (Set.Iio m))
    (bounds : ∀ i < m, f i < 3) (P Q : Word) :
    inContext P Q (some (transform m shift h v f l)) ≠ bad := by
  intro equality
  have hlen := context_length equality
  rw [transform_len] at hlen
  cases base with
  | longZero d => simp [adjacent] at hlen; omega
  | longNonzero d => simp [adjacent] at hlen; omega
  | short member =>
    simp only [shortRelations, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact no_large_support (by decide) f mono bounds
    · exact no_large_support (by decide) f mono bounds
    · exact no_large_support (by decide) f mono bounds
    · simp at hlen; omega
    · exact no_large_support (by decide) f mono bounds
    · exact same_endpoint_excluded 3 shift h v f 0 2 1 P Q equality
    · exact same_endpoint_excluded 2 shift h v f 0 1 1 P Q equality
    · simp at hlen; omega
    · exact no_large_support (by decide) f mono bounds

private theorem relation_right_excluded {m l r} (base : BaseRelation m l r)
    (shift : ℕ) (h v : Bool) (f : ℕ → ℕ) (mono : StrictMonoOn f (Set.Iio m))
    (bounds : ∀ i < m, f i < 3) (P Q : Word) :
    inContext P Q (r.map (transform m shift h v f)) ≠ bad := by
  intro equality
  cases base with
  | longZero d => cases equality
  | longNonzero d =>
    have hlen := context_length equality
    rw [transform_len] at hlen
    simp [adjacent] at hlen
    omega
  | short member =>
    simp only [shortRelations, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact no_large_support (by decide) f mono bounds
    · exact no_large_support (by decide) f mono bounds
    · exact no_large_support (by decide) f mono bounds
    · have hlen := context_length equality
      rw [transform_len] at hlen
      simp at hlen
      omega
    all_goals cases equality

private theorem isolated {u v : Operator} (h : Generated 3 u v) :
    ∀ P Q : Word, inContext P Q u = bad ↔ inContext P Q v = bad := by
  induction h with
  | refl => intro P Q; rfl
  | symm _ ih => intro P Q; exact (ih P Q).symm
  | trans _ _ ih₁ ih₂ => intro P Q; exact (ih₁ P Q).trans (ih₂ P Q)
  | @context u v before after _ _ _ ih =>
    intro P Q
    have context_comp (word : Operator) :
        inContext P Q (inContext before after word) =
          inContext (P ++ before) (after ++ Q) word := by
      cases word <;> simp [inContext, List.append_assoc]
    rw [context_comp, context_comp]
    exact ih _ _
  | relation base shift horizontal vertical f mono bounds =>
    intro P Q
    exact iff_of_false (relation_left_excluded base shift horizontal vertical f mono bounds P Q)
      (relation_right_excluded base shift horizontal vertical f mono bounds P Q)

private theorem not_generated : ¬ Generated 3 bad none := by
  intro h
  have result := (isolated h [] []).mp (by simp [inContext, bad])
  cases result

end OMA.S_arxiv_2601_03437

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_03437.main) := by
  open OMA.S_arxiv_2601_03437 in
  intro hypoth
  exact not_generated ((hypoth 3 (by decide) bad none
    (by simp [Operator.Valid, Word.Valid, bad, badWord])
    (by simp [Operator.Valid])).mp semantic_zero)
