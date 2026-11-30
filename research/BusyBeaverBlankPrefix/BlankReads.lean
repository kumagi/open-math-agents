import Five

/-! A nonhalting certificate for an infinite all-blank-read trajectory. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

def displacement : Dir → ℤ
  | .left => -1
  | .right => 1

structure BlankTrace (M : FiveMachine) where
  state : ℕ → Fin 5
  position : ℕ → ℤ
  symbol : ℕ → Fin 2
  direction : ℕ → Dir
  start_state : state 0=0
  start_position : position 0=0
  transition : ∀ n, M (state n) 0=some (some (state (n+1)),Stmt.write (symbol n) (direction n))
  move : ∀ n, position (n+1)=position n+displacement (direction n)

private theorem empty_nth (i : ℤ) : (Tape.mk₁ ([] : List (Fin 2))).nth i=0 := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem move_nth (T : Tape (Fin 2)) (d : Dir) (i : ℤ) :
    (T.move d).nth i=T.nth (i+displacement d) := by
  cases d
  · simpa only [displacement,sub_eq_add_neg] using Tape.move_left_nth T i
  · exact Tape.move_right_nth T i

/-- A proposed infinite blank-read run is the actual run if it never revisits a write of one. -/
theorem blankTrace_nonhalting {M : FiveMachine} (t : BlankTrace M)
    (h : ∀ i j : ℕ, i < j → t.symbol i=1 → t.position i≠t.position j) : ¬ M.IsHalting := by
  classical
  have trace (n : ℕ) :
      ∃ tape : Tape (Fin 2),
        M.multiStep (Machine.init []) n=some ⟨some (t.state n),tape⟩ ∧
        ∀ x : ℤ, tape.nth (x-t.position n)=
          if ∃ i < n, t.symbol i=1 ∧ t.position i=x then 1 else 0 := by
    induction n with
    | zero =>
      refine ⟨Tape.mk₁ [],by rw [Machine.multiStep_zero,t.start_state]; rfl,?_⟩
      intro x
      simp [empty_nth]
    | succ n ih =>
      obtain ⟨tape,ht,hi⟩ := ih
      have hhere : ¬ ∃ i < n, t.symbol i=1 ∧ t.position i=t.position n := by
        rintro ⟨i,hin,hs,he⟩
        exact h i n hin hs he
      have hread : tape.head=0 := by
        simpa [hhere] using hi (t.position n)
      let next := (tape.write (t.symbol n)).move (t.direction n)
      refine ⟨next,?_,?_⟩
      · rw [Machine.multiStep_succ,ht,Option.bind_some]
        simp [Machine.step,hread,t.transition,next]
      · intro x
        have hpos : x-t.position (n+1)+displacement (t.direction n)=x-t.position n := by
          rw [t.move]
          ring
        rw [show next=(tape.write (t.symbol n)).move (t.direction n) by rfl,
          move_nth,hpos,Tape.write_nth]
        by_cases hx : x=t.position n
        · subst x
          rw [sub_self,if_pos rfl]
          by_cases hsym : t.symbol n=1
          · rw [hsym,if_pos]
            exact ⟨n,Nat.lt_succ_self n,hsym,rfl⟩
          · have hzero : t.symbol n=0 := by
              have hh := (t.symbol n).isLt
              apply Fin.ext
              have hn : (t.symbol n).val≠1 := fun hn => hsym (Fin.ext hn)
              exact (by omega : (t.symbol n).val=(0:Fin 2).val)
            rw [hzero,if_neg]
            rintro ⟨i,hi,hsi,hei⟩
            exact hhere ⟨i,by
              by_contra! hni
              have he : i=n := by omega
              exact hsym (he ▸ hsi),hsi,hei⟩
        · rw [if_neg (sub_ne_zero.mpr hx),hi]
          congr 1
          apply propext
          constructor
          · rintro ⟨i,hi,hsi,hei⟩
            exact ⟨i,by omega,hsi,hei⟩
          · rintro ⟨i,hi,hsi,hei⟩
            have hne : i≠n := by intro he; subst i; exact hx hei.symm
            exact ⟨i,by omega,hsi,hei⟩
  intro hM
  obtain ⟨n,hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  obtain ⟨tape,hs,_⟩ := trace (n+1)
  have hn' : M.multiStep (Machine.init []) (n+1)=none := hn
  rw [hs] at hn'
  contradiction

end BlankPrefix

#print axioms BlankPrefix.blankTrace_nonhalting
