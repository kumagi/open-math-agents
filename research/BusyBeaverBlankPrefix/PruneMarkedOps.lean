import ObserveSafe

/-! A terminal instruction at the first marked read already fixes the runtime. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

private theorem first_read_cfg {M : FiveMachine} {fuel n : ℕ} {q : Fin 5}
    (h : observeBlank M (Machine.init []) fuel=.readOne n q) :
    ∃ tape : Tape (Fin 2), M.multiStep (Machine.init []) n=some ⟨some q,tape⟩ ∧ tape.head=1 := by
  have hh := observeBlank_sound M (Machine.init []) fuel
  rw [h] at hh
  obtain ⟨⟨⟨r,tape⟩,hstep,hr,hhead⟩,_⟩ := hh
  change r=some q at hr
  subst r
  exact ⟨tape,hstep,hhead⟩

theorem firstReadOne_halt_now {M : FiveMachine} {fuel n : ℕ} {q : Fin 5}
    (h : observeBlank M (Machine.init []) fuel=.readOne n q)
    (hhalt : M q 1=none) : M.haltingNumber=n := by
  obtain ⟨tape,ht,hhead⟩ := first_read_cfg h
  apply Machine.haltingNumber_def M n ⟨_,ht⟩
  rw [Machine.multiStep_succ,ht,Option.bind_some]
  simp [Machine.step,hhead,hhalt]

theorem firstReadOne_halt_after {M : FiveMachine} {fuel n : ℕ} {q : Fin 5} {cmd : Stmt (Fin 2)}
    (h : observeBlank M (Machine.init []) fuel=.readOne n q)
    (hhalt : M q 1=some (none,cmd)) : M.haltingNumber=(n+1:ℕ) := by
  obtain ⟨tape,ht,hhead⟩ := first_read_cfg h
  let stop : Cfg (Fin 2) (Fin 5) := ⟨none,(tape.write cmd.symbol).move cmd.dir⟩
  have hs : M.multiStep (Machine.init []) (n+1)=some stop := by
    rw [Machine.multiStep_succ,ht,Option.bind_some]
    cases cmd
    simp_all [Machine.step,stop]
  apply Machine.haltingNumber_def M (n+1) ⟨stop,hs⟩
  rw [Machine.multiStep_succ,hs]
  rfl


private def withinFuel (fuel : ℕ) : BlankOutcome → Prop
  | .unresolved => True
  | .halted n => n≤fuel
  | .readOne n _ => n < fuel

private theorem within_advance (fuel : ℕ) (outcome : BlankOutcome)
    (h : withinFuel fuel outcome) : withinFuel (fuel+1) outcome.advance := by
  cases outcome <;> simp_all [withinFuel,BlankOutcome.advance]

private theorem observeBlank_within (M : FiveMachine) (c : Cfg (Fin 2) (Fin 5)) (fuel : ℕ) :
    withinFuel fuel (observeBlank M c fuel) := by
  induction fuel generalizing c with
  | zero => trivial
  | succ n ih =>
    rw [observeBlank]
    cases hq : c.q with
    | none => simp [withinFuel]
    | some q =>
      by_cases hhead : c.tape.head=1
      · simp [hhead,withinFuel]
      · change withinFuel _ (if c.tape.head=1 then .readOne 0 q else _)
        rw [if_neg hhead]
        cases hs : M.step c with
        | none => simp [withinFuel]
        | some next =>
          by_cases hnext : next.q.isNone
          · simp [hnext,withinFuel]
          · change withinFuel _ (if next.q.isNone then .halted 1 else _)
            rw [if_neg hnext]
            exact within_advance n _ (ih next)

/-- Every run lasting more than nine steps uses a running read-one instruction by step eight. -/
theorem long_halter_uses_running_marked_row {M : FiveMachine} {start : Fin 5} {d : Dir}
    (hz : M 0 0=some (some start,Stmt.write 0 d)) (hh : M.IsHalting)
    (hlong : 9 < M.haltingNumber) :
    ∃ n q r cmd, n < 9 ∧ observeBlank M (Machine.init []) 9=.readOne n q ∧
      M q 1=some (some r,cmd) := by
  have hb := observeBlank_within M (Machine.init []) 9
  cases ho : observeBlank M (Machine.init []) 9 with
  | unresolved => exact False.elim (unresolved_nonhalting hz ho hh)
  | halted n =>
    rw [ho] at hb
    change n≤9 at hb
    have hh := observeBlank_halts ho
    rw [hh] at hlong
    have h : M.haltingNumber ≤ (9:ℕ) := by rw [hh]; exact_mod_cast hb
    rw [hh] at h
    exact False.elim ((not_lt_of_ge h) hlong)
  | readOne n q =>
    rw [ho] at hb
    change n < 9 at hb
    cases he : M q 1 with
    | none =>
      rw [firstReadOne_halt_now ho he] at hlong
      have h : (n:ℕ∞)≤9 := by exact_mod_cast (show n≤9 by omega)
      exact False.elim ((not_lt_of_ge h) hlong)
    | some value =>
      obtain ⟨r,cmd⟩ := value
      cases r with
      | none =>
        have hh := firstReadOne_halt_after ho he
        rw [hh] at hlong
        have h : M.haltingNumber ≤ (9:ℕ) := by
          rw [hh]
          exact_mod_cast (show n+1≤9 by omega)
        rw [hh] at h
        exact False.elim ((not_lt_of_ge h) hlong)
      | some r => exact ⟨n,q,r,cmd,hb,rfl,he⟩

end BlankPrefix

#print axioms BlankPrefix.firstReadOne_halt_now
#print axioms BlankPrefix.firstReadOne_halt_after

#print axioms BlankPrefix.long_halter_uses_running_marked_row
