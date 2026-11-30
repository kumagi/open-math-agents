import FirstReadOne

/-! Completeness of the finite partition into halt, first marked read and certified infinite run. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

private def tapeMatches (tape : Tape (Fin 2)) (head : ℤ) (marks : List ℤ) : Prop :=
  ∀ x : ℤ, tape.nth (x-head)=if x∈marks then 1 else 0

private theorem initial_matches : tapeMatches (Tape.mk₁ []) 0 [] := by
  intro x
  simp only [sub_zero,List.not_mem_nil,ite_false]
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

private theorem move_nth (tape : Tape (Fin 2)) (d : Dir) (i : ℤ) :
    (tape.move d).nth i=tape.nth (i+displacement d) := by
  cases d
  · simpa only [displacement,sub_eq_add_neg] using Tape.move_left_nth tape i
  · exact Tape.move_right_nth tape i

private theorem matches_after {tape : Tape (Fin 2)} {head : ℤ} {marks : List ℤ}
    (h : tapeMatches tape head marks) (hblank : head∉marks) (cmd : Stmt (Fin 2)) :
    tapeMatches ((tape.write cmd.symbol).move cmd.dir) (head+displacement cmd.dir)
      (if cmd.symbol=1 then head::marks else marks) := by
  intro x
  rw [move_nth,show x-(head+displacement cmd.dir)+displacement cmd.dir=x-head by ring,
    Tape.write_nth]
  by_cases hx : x=head
  · subst x
    by_cases hs : cmd.symbol=1
    · simp [hs]
    · simp [head_zero hs,hblank]
  · rw [if_neg (sub_ne_zero.mpr hx),h]
    by_cases hs : cmd.symbol=1 <;> simp [hs,hx]

private theorem advance_open (o : BlankOutcome) :
    o.advance=.unresolved ↔ o=.unresolved := by
  cases o <;> simp [BlankOutcome.advance]

private theorem observe_open_iff {M : FiveMachine} {tape : Tape (Fin 2)} {head : ℤ}
    {marks : List ℤ} {q : Fin 5} (h : tapeMatches tape head marks) (fuel : ℕ) :
    observeBlank M ⟨some q,tape⟩ fuel=.unresolved ↔
      blankSafeFrom M q head marks fuel=true := by
  induction fuel generalizing tape head marks q with
  | zero => simp [observeBlank,blankSafeFrom]
  | succ n ih =>
    have ht : tape.head=(if head∈marks then (1:Fin 2) else 0) := by
      simpa using h head
    by_cases hm : head∈marks
    · have hone : tape.head=1 := by simpa [hm] using ht
      cases he : M q 0 with
      | none => simp [observeBlank,blankSafeFrom,he,hone]
      | some entry =>
        obtain ⟨r,cmd⟩ := entry
        cases r <;> simp [observeBlank,blankSafeFrom,he,hone,hm]
    · have hzero : tape.head=0 := by simpa [hm] using ht
      have hstep : M.step ⟨some q,tape⟩=(M q 0).map
          (fun (r,cmd) => ⟨r,(tape.write cmd.symbol).move cmd.dir⟩) := by
        simp only [Machine.step,hzero]
      cases he : M q 0 with
      | none => simp [observeBlank,blankSafeFrom,he,hstep,hzero]
      | some entry =>
        obtain ⟨r,cmd⟩ := entry
        cases r with
        | none => simp [observeBlank,blankSafeFrom,he,hstep,hzero]
        | some r =>
          simp only [observeBlank,hzero,show (0:Fin 2)≠1 by decide,if_false,
            hstep,he,Option.map_some,Option.isNone_some,Bool.false_eq_true,if_false,blankSafeFrom]
          have hc : marks.contains head=false := by simpa using hm
          rw [advance_open,hc]
          simpa using ih (matches_after h hm cmd)

private theorem walk_front {g : Fin 5 → Option (Fin 5)} (q : Fin 5) (n : ℕ) :
    walk g q (n+1)=(g q).bind (fun r => walk g r n) := by
  induction n with
  | zero => cases he : g q <;> simp [walk,he]
  | succ n ih =>
    rw [walk,ih]
    cases he : g q <;> simp [walk]

private theorem safe_gives_walk {M : FiveMachine} {q : Fin 5} {head : ℤ} {marks : List ℤ}
    {fuel n : ℕ} (hle : n≤fuel) (h : blankSafeFrom M q head marks fuel) :
    (walk (blankSuccessor M) q n).isSome := by
  induction n generalizing fuel q head marks with
  | zero => rfl
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [walk_front]
      cases he : M q 0 with
      | none => simp [blankSafeFrom,he] at h
      | some value =>
        obtain ⟨r,cmd⟩ := value
        cases r with
        | none => simp [blankSafeFrom,he] at h
        | some r =>
          rw [blankSafeFrom,he] at h
          simp only [blankSuccessor,he,Option.bind_some]
          exact ih (by omega) (Bool.and_eq_true_iff.mp h).2

/-- A blank table left unresolved after nine positions forces nonhalting for all completions. -/
theorem unresolved_nonhalting {M : FiveMachine} {q : Fin 5} {d : Dir}
    (hz : M 0 0=some (some q,Stmt.write 0 d))
    (h : observeBlank M (Machine.init []) 9=.unresolved) : ¬ M.IsHalting := by
  have hs := (observe_open_iff (M := M) (q := 0) initial_matches 9).mp h
  apply shortBlankSafe_sound hz
  exact Bool.and_eq_true_iff.mpr ⟨safe_gives_walk (by decide) hs,hs⟩

theorem unresolved_completions {raw : EncodedRows} (h : observeTable raw=.unresolved)
    (readOne : MarkedRows) : ¬ (complete raw readOne).IsHalting := by
  apply unresolved_nonhalting (q := 1) (d := .right) rfl
  rw [observeTable_completions,h]

end BlankPrefix

#print axioms BlankPrefix.unresolved_nonhalting
#print axioms BlankPrefix.unresolved_completions
