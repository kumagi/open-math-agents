import PeriodicReads
import Straight

/-! Constructing the periodic blank trace directly from the blank-read graph. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

/-- The next state of a running blank-read instruction. -/
def blankSuccessor (M : FiveMachine) (q : Fin 5) : Option (Fin 5) :=
  (M q 0).bind Prod.fst

private def blankStmt (M : FiveMachine) (q : Fin 5) : Stmt (Fin 2) :=
  ((M q 0).map Prod.snd).getD (.write 0 .left)

private def graphState (M : FiveMachine) (n : ℕ) : Fin 5 :=
  (walk (blankSuccessor M) 0 n).getD 0

private def graphPosition (M : FiveMachine) : ℕ → ℤ
  | 0 => 0
  | n+1 => graphPosition M n + displacement (blankStmt M (graphState M n)).dir

private theorem graphState_some {M : FiveMachine}
    (hrun : ∀ n, (walk (blankSuccessor M) 0 n).isSome) (n : ℕ) :
    walk (blankSuccessor M) 0 n=some (graphState M n) := by
  have h := hrun n
  unfold graphState
  cases hh : walk (blankSuccessor M) 0 n <;> simp_all

/-- Reaching step five in the blank-read graph gives an infinite candidate trace. -/
def graphTrace (M : FiveMachine) (h : (walk (blankSuccessor M) 0 5).isSome) :
    BlankTrace M where
  state := graphState M
  position := graphPosition M
  symbol := fun n => (blankStmt M (graphState M n)).symbol
  direction := fun n => (blankStmt M (graphState M n)).dir
  start_state := rfl
  start_position := rfl
  transition := by
    intro n
    have hrun : ∀ n, (walk (blankSuccessor M) 0 n).isSome :=
      full_walk_never_exits (by simpa using h)
    have hn := graphState_some hrun n
    have hs := graphState_some hrun (n+1)
    rw [walk,hn,Option.bind_some] at hs
    unfold blankSuccessor at hs
    cases he : M (graphState M n) 0 with
    | none => simp [he] at hs
    | some result =>
      obtain ⟨s,⟨a,d⟩⟩ := result
      simp [he,blankStmt] at hs ⊢
      exact hs
  move := fun _ => rfl

/-- A repetition by step five supplies the phase and drift formulas. -/
theorem graphTrace_repeats {M : FiveMachine} (h : (walk (blankSuccessor M) 0 5).isSome) :
    ∃ u : PeriodicBlankTrace (graphTrace M h), u.preperiod+u.period ≤ 5 := by
  let f := graphState M
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin 6 => f k.val) (by decide)
  have hab : ∃ a b : ℕ, a < b ∧ b ≤ 5 ∧ f a=f b := by
    have hne : i.val≠j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨i,j,hlt,by omega,heq⟩
    · exact ⟨j,i,hlt,by omega,heq.symm⟩
  obtain ⟨a,b,hab,hb,he⟩ := hab
  let p := b-a
  have hp : 0 < p := by dsimp [p]; omega
  have hap : a+p=b := by dsimp [p]; omega
  let t := graphTrace M h
  let drift := t.position (a+p)-t.position a
  have hrun : ∀ n, (walk (blankSuccessor M) 0 n).isSome :=
    full_walk_never_exits (by simpa using h)
  have hw (r : ℕ) : walk (blankSuccessor M) 0 (a+p+r)=walk (blankSuccessor M) 0 (a+r) := by
    induction r with
    | zero => rw [Nat.add_zero,Nat.add_zero,hap,graphState_some hrun,graphState_some hrun]; exact congrArg some he.symm
    | succ r ih =>
      change walk (blankSuccessor M) 0 (a+p+r+1)=walk (blankSuccessor M) 0 (a+r+1)
      rw [walk,walk,ih]
  have hstate (r : ℕ) : t.state (a+p+r)=t.state (a+r) :=
    congrArg (fun q => q.getD 0) (hw r)
  have hpos (r : ℕ) : t.position (a+p+r)=t.position (a+r)+drift := by
    induction r with
    | zero => simp [drift]
    | succ r ih =>
      change t.position (a+p+r+1)=t.position (a+r+1)+drift
      rw [t.move,t.move,ih,show t.direction (a+p+r)=t.direction (a+r) from
        congrArg (fun q => (blankStmt M q).dir) (hstate r)]
      ring
  refine ⟨⟨a,p,hp,drift,?_,?_⟩,by rw [hap]; exact hb⟩
  · intro k r _
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a+(k+1)*p+r=a+p+(k*p+r) by rw [Nat.add_mul,one_mul]; omega,
        hpos,← Nat.add_assoc,ih,Nat.cast_succ]
      ring
  · intro k r _
    apply congrArg (fun q => (blankStmt M q).symbol)
    change t.state (a+k*p+r)=t.state (a+r)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a+(k+1)*p+r=a+p+(k*p+r) by rw [Nat.add_mul,one_mul]; omega,
        hstate,← Nat.add_assoc,ih]

end BlankPrefix

#print axioms BlankPrefix.graphTrace_repeats
