import BlankHorizon
import FiveCounts

/-! Executable nonhalting verifier using only the blank-read instructions. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

def blankSafeFrom (M : FiveMachine) (q : Fin 5) (head : ℤ) (marks : List ℤ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    match M q 0 with
    | some (some next,cmd) =>
      !marks.contains head && blankSafeFrom M next (head+displacement cmd.dir)
        (if cmd.symbol=1 then head::marks else marks) n
    | _ => false

def blankSafe (M : FiveMachine) : Bool :=
  (walk (blankSuccessor M) 0 5).isSome && blankSafeFrom M 0 0 [] 25

private def writtenMarks {M : FiveMachine} (t : BlankTrace M) : ℕ → List ℤ
  | 0 => []
  | n+1 => if t.symbol n=1 then t.position n::writtenMarks t n else writtenMarks t n

private theorem mem_writtenMarks {M : FiveMachine} (t : BlankTrace M) {i j : ℕ}
    (hij : i < j) (hi : t.symbol i=1) : t.position i ∈ writtenMarks t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i
      simp [writtenMarks,hi]
    · have h := ih (by omega)
      by_cases hmark : t.symbol j=1
      · simp [writtenMarks,hmark,h]
      · simpa [writtenMarks,hmark] using h

theorem blankSafeFrom_trace {M : FiveMachine}
    (hwalk : (walk (blankSuccessor M) 0 5).isSome) {fuel : ℕ}
    (hcheck : blankSafeFrom M 0 0 [] fuel) :
    ∀ i j, i < j → j < fuel → (graphTrace M hwalk).symbol i=1 →
      (graphTrace M hwalk).position i≠(graphTrace M hwalk).position j := by
  let t := graphTrace M hwalk
  have advance (n : ℕ) :
      blankSafeFrom M (t.state n) (t.position n) (writtenMarks t n) (fuel-n) = true := by
    induction n with
    | zero => simpa [t.start_state,t.start_position,writtenMarks] using hcheck
    | succ n ih =>
      by_cases hlt : n < fuel
      · have he : fuel-n=(fuel-(n+1))+1 := by omega
        rw [he,blankSafeFrom,t.transition] at ih
        rw [writtenMarks,t.move]
        exact (Bool.and_eq_true_iff.mp ih).2
      · have he : fuel-(n+1)=0 := by omega
        simp [he,blankSafeFrom]
  intro i j hij hj hi he
  have hstep := advance j
  have hj' : fuel-j=(fuel-(j+1))+1 := by omega
  rw [hj',blankSafeFrom,t.transition] at hstep
  have hno := (Bool.and_eq_true_iff.mp hstep).1
  have hmem := mem_writtenMarks t hij hi
  change t.position i=t.position j at he
  rw [he] at hmem
  simp [hmem] at hno

theorem blankSafe_sound {M : FiveMachine} (h : blankSafe M) : ¬ M.IsHalting := by
  obtain ⟨hwalk,hcheck⟩ := Bool.and_eq_true_iff.mp h
  exact no_halt_of_blank_horizon hwalk (blankSafeFrom_trace hwalk hcheck)

theorem blankSafeFrom_congr {M M' : FiveMachine} (h : ∀ q, M q 0=M' q 0)
    (q : Fin 5) (head : ℤ) (mark : List ℤ) (n : ℕ) :
    blankSafeFrom M q head mark n=blankSafeFrom M' q head mark n := by
  induction n generalizing q head mark with
  | zero => rfl
  | succ n ih =>
    rw [blankSafeFrom,blankSafeFrom,h]
    cases he : M' q 0 with
    | none => rfl
    | some x =>
      obtain ⟨r,cmd⟩ := x
      cases r <;> simp [ih]

theorem blankSafe_congr {M M' : FiveMachine} (h : ∀ q, M q 0=M' q 0) :
    blankSafe M=blankSafe M' := by
  have hsucc : blankSuccessor M=blankSuccessor M' := by
    funext q
    rw [blankSuccessor,blankSuccessor,h]
  simp only [blankSafe,hsucc,blankSafeFrom_congr h]

def certifiedBlankTable (raw : EncodedRows) : Bool :=
  blankSafe (complete raw fun _ => 0)

theorem certifiedBlankTable_completions {raw : EncodedRows} (h : certifiedBlankTable raw)
    (readOne : MarkedRows) : ¬ (complete raw readOne).IsHalting := by
  apply blankSafe_sound
  rw [blankSafe_congr (M := complete raw readOne)
    (M' := complete raw fun _ => 0) (fun _ => rfl)]
  exact h

end BlankPrefix

#print axioms BlankPrefix.blankSafe_sound
#print axioms BlankPrefix.certifiedBlankTable_completions
