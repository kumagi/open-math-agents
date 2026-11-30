import TightHorizon
import BlankDecision

/-! A sharp executable blank-read certificate for the write-zero start. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

def shortBlankSafe (M : FiveMachine) : Bool :=
  (walk (blankSuccessor M) 0 5).isSome && blankSafeFrom M 0 0 [] 9

theorem shortBlankSafe_sound {M : FiveMachine} {q : Fin 5} {d : Dir}
    (hzero : M 0 0=some (some q,Stmt.write 0 d)) (h : shortBlankSafe M) :
    ¬ M.IsHalting := by
  obtain ⟨hwalk,hcheck⟩ := Bool.and_eq_true_iff.mp h
  have hz : (graphTrace M hwalk).symbol 0=0 := by
    have ht := (graphTrace M hwalk).transition 0
    rw [(graphTrace M hwalk).start_state,hzero] at ht
    exact (congrArg (fun x => x.map fun (r,cmd) => cmd.symbol) ht |> Option.some.inj).symm
  exact no_halt_of_nine_blank_positions hwalk hz (blankSafeFrom_trace hwalk hcheck)

theorem shortBlankSafe_congr {M M' : FiveMachine} (h : ∀ q, M q 0=M' q 0) :
    shortBlankSafe M=shortBlankSafe M' := by
  have hsucc : blankSuccessor M=blankSuccessor M' := by
    funext q
    rw [blankSuccessor,blankSuccessor,h]
  simp only [shortBlankSafe,hsucc,blankSafeFrom_congr h]

def shortBlankTable (raw : EncodedRows) : Bool :=
  shortBlankSafe (complete raw fun _ => 0)

theorem shortBlankTable_completions {raw : EncodedRows} (h : shortBlankTable raw)
    (readOne : MarkedRows) : ¬ (complete raw readOne).IsHalting := by
  apply shortBlankSafe_sound (q := 1) (d := .right) rfl
  rw [shortBlankSafe_congr (M := complete raw readOne)
    (M' := complete raw fun _ => 0) (fun _ => rfl)]
  exact h

/-- Eight positions cannot certify this class: its first read of one is at time eight. -/
theorem eight_blank_positions_sharp :
    ∃ M : FiveMachine, M 0 0=some (some 1,Stmt.write 0 Dir.right) ∧
      (walk (blankSuccessor M) 0 5).isSome ∧ blankSafeFrom M 0 0 [] 8=true ∧
      M.haltingNumber=8 := by
  let M := complete (9,13,17,4) fun _ => 0
  refine ⟨M,rfl,rfl,rfl,?_⟩
  have hsome : M.multiStep (Machine.init []) 8≠none := by
    rw [← Option.isSome_iff_ne_none]
    rfl
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hsome
  exact Machine.haltingNumber_def M 8 ⟨c,hc⟩ (by rfl)

end BlankPrefix

#print axioms BlankPrefix.shortBlankSafe_sound
#print axioms BlankPrefix.shortBlankTable_completions
#print axioms BlankPrefix.eight_blank_positions_sharp
