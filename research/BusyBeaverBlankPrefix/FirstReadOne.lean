import NineDecision

/-! An executable partition by halt or first read of one on the initially blank tape. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

inductive BlankOutcome where
  | unresolved
  | halted (steps : ℕ)
  | readOne (steps : ℕ) (state : Fin 5)
deriving DecidableEq

def BlankOutcome.advance : BlankOutcome → BlankOutcome
  | .unresolved => .unresolved
  | .halted n => .halted (n+1)
  | .readOne n q => .readOne (n+1) q

def observeBlank (M : FiveMachine) (c : Cfg (Fin 2) (Fin 5)) : ℕ → BlankOutcome
  | 0 => .unresolved
  | n+1 =>
    match c.q with
    | none => .halted 0
    | some q =>
      if c.tape.head=1 then .readOne 0 q
      else match M.step c with
        | none => .halted 0
        | some next =>
          if next.q.isNone then .halted 1
          else (observeBlank M next n).advance

def observedOutcome (M : FiveMachine) (start : Cfg (Fin 2) (Fin 5)) : BlankOutcome → Prop
  | .unresolved => True
  | .halted n => ∃ c, M.multiStep start n=some c ∧ M.step c=none
  | .readOne n q =>
    (∃ c, M.multiStep start n=some c ∧ c.q=some q ∧ c.tape.head=1) ∧
    ∀ j < n, ∀ c, M.multiStep start j=some c → c.tape.head=0

private theorem multistep_front {M : FiveMachine} {c next : Cfg (Fin 2) (Fin 5)}
    (h : M.step c=some next) (n : ℕ) : M.multiStep c (n+1)=M.multiStep next n := by
  rw [show n+1=1+n by omega,multistep_add,Machine.multiStep_one,h,Option.bind_some]

private theorem observe_advance {M : FiveMachine} {c next : Cfg (Fin 2) (Fin 5)}
    (h : M.step c=some next) (hzero : c.tape.head=0) {o : BlankOutcome}
    (ho : observedOutcome M next o) : observedOutcome M c o.advance := by
  cases o with
  | unresolved => trivial
  | halted n =>
    obtain ⟨stop,hc,hs⟩ := ho
    exact ⟨stop,(multistep_front h n).trans hc,hs⟩
  | readOne n q =>
    obtain ⟨⟨stop,hc,hq,hone⟩,hfree⟩ := ho
    refine ⟨⟨stop,(multistep_front h n).trans hc,hq,hone⟩,?_⟩
    intro j hj s hs
    cases j with
    | zero =>
      have he : c=s := Option.some.inj hs
      exact he ▸ hzero
    | succ j =>
      rw [multistep_front h] at hs
      exact hfree j (by omega) s hs

theorem head_zero {a : Fin 2} (h : a≠1) : a=0 := by
  fin_cases a <;> first | rfl | exact False.elim (h rfl)

theorem observeBlank_sound (M : FiveMachine) (c : Cfg (Fin 2) (Fin 5)) (fuel : ℕ) :
    observedOutcome M c (observeBlank M c fuel) := by
  induction fuel generalizing c with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q,tape⟩ := c
    cases q with
    | none =>
      exact ⟨⟨none,tape⟩,rfl,rfl⟩
    | some q =>
      let c : Cfg (Fin 2) (Fin 5) := ⟨some q,tape⟩
      by_cases hone : tape.head=1
      · change observedOutcome M c (if tape.head=1 then .readOne 0 q else _)
        rw [if_pos hone]
        exact ⟨⟨c,rfl,rfl,hone⟩,fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      · have hz := head_zero hone
        change observedOutcome M c (if tape.head=1 then .readOne 0 q else _)
        rw [if_neg hone]
        cases he : M.step c with
        | none => exact ⟨c,rfl,he⟩
        | some next =>
          by_cases hq : next.q.isNone
          · simp only [if_pos hq]
            have hn : next.q=none := Option.isNone_iff_eq_none.mp hq
            have hs : M.step next=none := by
              obtain ⟨z,t⟩ := next
              change z=none at hn
              subst z
              rfl
            exact ⟨next,he,hs⟩
          · simp only [if_neg hq]
            exact observe_advance he hz (ih next)

theorem observeBlank_halts {M : FiveMachine} {fuel n : ℕ}
    (h : observeBlank M (Machine.init []) fuel=.halted n) : M.haltingNumber=n := by
  have ho := observeBlank_sound M (Machine.init []) fuel
  rw [h] at ho
  obtain ⟨c,hc,hn⟩ := ho
  apply Machine.haltingNumber_def M n ⟨c,hc⟩
  rw [Machine.multiStep_succ,hc,Option.bind_some,hn]

theorem observeBlank_congr {M M' : FiveMachine} (h : ∀ q, M q 0=M' q 0)
    (c : Cfg (Fin 2) (Fin 5)) (fuel : ℕ) :
    observeBlank M c fuel=observeBlank M' c fuel := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    obtain ⟨q,tape⟩ := c
    cases q with
    | none => rfl
    | some q =>
      let c : Cfg (Fin 2) (Fin 5) := ⟨some q,tape⟩
      by_cases hp : tape.head=1
      · change (if tape.head=1 then BlankOutcome.readOne 0 q else _) = (if tape.head=1 then .readOne 0 q else _)
        rw [if_pos hp,if_pos hp]
      · have hz := head_zero hp
        have he : M.step c=M'.step c := by
          change (M q tape.head).map _=(M' q tape.head).map _
          rw [hz,h]
        change (if tape.head=1 then BlankOutcome.readOne 0 q else _) = (if tape.head=1 then .readOne 0 q else _)
        rw [if_neg hp,if_neg hp,he]
        cases he' : M'.step c <;> simp [ih]

def observeTable (raw : EncodedRows) : BlankOutcome :=
  observeBlank (complete raw fun _ => 0) (Machine.init []) 9

theorem observeTable_completions (raw : EncodedRows) (readOne : MarkedRows) :
    observeBlank (complete raw readOne) (Machine.init []) 9=observeTable raw :=
  observeBlank_congr (M := complete raw readOne) (M' := complete raw fun _ => 0)
    (fun _ => rfl) _ _

end BlankPrefix

#print axioms BlankPrefix.observeBlank_sound
#print axioms BlankPrefix.observeBlank_halts
#print axioms BlankPrefix.observeTable_completions
