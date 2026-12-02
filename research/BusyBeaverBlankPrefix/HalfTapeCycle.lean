import PartialRuns

/-! Soundness of recurring head-relative half-tapes under drift. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

structure TapeSegment (M : Machine Γ Λ) (length : ℕ) where
  state : ℕ → Λ
  tape : ℕ → Tape Γ
  head : ℕ → ℤ
  start_head : head 0=0
  step : ∀ i < length, ∃ cmd : Stmt Γ,
    M (state i) (tape i).head=some (some (state (i+1)),cmd) ∧
    tape (i+1)=((tape i).write cmd.symbol).move cmd.dir ∧
    head (i+1)=head i+displacement cmd.dir

private theorem move_index (T : Tape Γ) (d : Dir) (i : ℤ) :
    (T.move d).nth i=T.nth (i+displacement d) := by
  cases d
  · simpa only [displacement,sub_eq_add_neg] using Tape.move_left_nth T i
  · exact Tape.move_right_nth T i

private theorem replay_half_tape {M : Machine Γ Λ} {length : ℕ} (t : TapeSegment M length)
    (orientation cut : ℤ) (inside : ∀ i < length, cut ≤ orientation*t.head i)
    (initial : Tape Γ) (agree : ∀ z, cut ≤ orientation*z → initial.nth z=(t.tape 0).nth z) :
    ∀ n ≤ length, ∃ T : Tape Γ,
      M.multiStep ⟨some (t.state 0),initial⟩ n=some ⟨some (t.state n),T⟩ ∧
      ∀ z, cut ≤ orientation*(z+t.head n) → T.nth z=(t.tape n).nth z := by
  intro n hn
  induction n with
  | zero =>
    exact ⟨initial,rfl,by simpa only [t.start_head,add_zero] using agree⟩
  | succ n ih =>
    obtain ⟨T,hr,ha⟩ := ih (by omega)
    obtain ⟨cmd,hm,ht,hpos⟩ := t.step n (by omega)
    have hhere : T.head=(t.tape n).head := by
      simpa only [Tape.nth_zero,zero_add] using ha 0 (by simpa using inside n (by omega))
    refine ⟨(T.write cmd.symbol).move cmd.dir,?_,?_⟩
    · rw [Machine.multiStep_succ,hr,Option.bind_some]
      cases cmd
      simp [Machine.step,hhere,hm]
    · intro z hz
      rw [ht,move_index,move_index,Tape.write_nth,Tape.write_nth]
      by_cases he : z+displacement cmd.dir=0
      · simp [he]
      · rw [if_neg he,if_neg he]
        apply ha
        rw [hpos] at hz
        convert hz using 1
        ring

/-- Replaying a period preserves its forward half-tape when the net displacement points into it. -/
theorem half_tape_cycle_nonhalting {M : Machine Γ Λ} {start length : ℕ}
    (t : TapeSegment M length) (positive : 0 < length) (orientation cut : ℤ)
    (entered : M.multiStep (Machine.init []) start=some ⟨some (t.state 0),t.tape 0⟩)
    (inside : ∀ i < length, cut ≤ orientation*t.head i)
    (returns : t.state length=t.state 0)
    (drift : 0 ≤ orientation*t.head length)
    (match_end : ∀ z, cut ≤ orientation*z → (t.tape length).nth z=(t.tape 0).nth z) :
    ¬ M.IsHalting := by
  have loop (k : ℕ) : ∃ T : Tape Γ,
      M.multiStep (Machine.init []) (start+k*length)=some ⟨some (t.state 0),T⟩ ∧
      ∀ z, cut ≤ orientation*z → T.nth z=(t.tape 0).nth z := by
    induction k with
    | zero => exact ⟨t.tape 0,by simpa using entered,fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨T,hT,hmatch⟩ := ih
      obtain ⟨U,hU,hfuture⟩ := replay_half_tape t orientation cut inside T hmatch length le_rfl
      refine ⟨U,?_,?_⟩
      · rw [Nat.succ_mul,← Nat.add_assoc,multistep_add,hT,Option.bind_some,hU,returns]
      · intro z hz
        have hshift : cut ≤ orientation*(z+t.head length) := by
          rw [mul_add]
          exact hz.trans (le_add_of_nonneg_right drift)
        exact (hfuture z hshift).trans (match_end z hz)
  intro hM
  obtain ⟨j,hj⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  have hle : j+1 ≤ start+(j+1)*length :=
    (Nat.le_mul_of_pos_right _ positive).trans (Nat.le_add_left _ _)
  have hnone : M.multiStep (Machine.init []) (start+(j+1)*length)=none :=
    Machine.multiStep_eq_none_mono hj hle
  obtain ⟨_,hr,_⟩ := loop (j+1)
  rw [hr] at hnone
  contradiction

/-- The same half-tape period is valid for any machine with the required rows. -/
def TapeSegment.changeMachine {M N : Machine Γ Λ} {length : ℕ} (t : TapeSegment M length)
    (agree : ∀ i < length, M (t.state i) (t.tape i).head=N (t.state i) (t.tape i).head) :
    TapeSegment N length where
  state := t.state
  tape := t.tape
  head := t.head
  start_head := t.start_head
  step := by
    intro i hi
    obtain ⟨cmd,hm,ht,hx⟩ := t.step i hi
    exact ⟨cmd,(agree i hi).symm.trans hm,ht,hx⟩

/-- A drifting cycle verified with assigned rows persists under all completions. -/
theorem half_tape_cycle_assigned_rows {M N : FiveMachine} {start length : ℕ} {known : Fin 5 → Prop}
    (t : TapeSegment M length) (positive : 0 < length) (orientation cut : ℤ)
    (hzero : ∀ q, M q 0=N q 0) (hone : ∀ q, known q → M q 1=N q 1)
    (hprefix : ∀ i < start, ∀ q tape, M.multiStep (Machine.init []) i=some ⟨some q,tape⟩ →
      tape.head=0 ∨ known q)
    (hvisit : ∀ i < length, (t.tape i).head=0 ∨ known (t.state i))
    (entered : M.multiStep (Machine.init []) start=some ⟨some (t.state 0),t.tape 0⟩)
    (inside : ∀ i < length, cut ≤ orientation*t.head i)
    (returns : t.state length=t.state 0)
    (drift : 0 ≤ orientation*t.head length)
    (match_end : ∀ z, cut ≤ orientation*z → (t.tape length).nth z=(t.tape 0).nth z) :
    ¬ N.IsHalting := by
  let u := t.changeMachine (fun i hi => agree_on_assigned_rows hzero hone (hvisit i hi))
  have hn := (same_run_assigned_rows hzero hone hprefix start le_rfl).trans entered
  exact half_tape_cycle_nonhalting u positive orientation cut hn inside returns drift match_end

/-- A drifting cycle that has consulted just one read-one row is valid for all completions. -/
theorem half_tape_cycle_one_marked_row {M N : FiveMachine} {start length : ℕ} {s : Fin 5}
    (t : TapeSegment M length) (positive : 0 < length) (orientation cut : ℤ)
    (hzero : ∀ q, M q 0=N q 0) (hone : M s 1=N s 1)
    (hprefix : ∀ i < start, ∀ q tape, M.multiStep (Machine.init []) i=some ⟨some q,tape⟩ →
      tape.head=0 ∨ q=s)
    (hvisit : ∀ i < length, (t.tape i).head=0 ∨ t.state i=s)
    (entered : M.multiStep (Machine.init []) start=some ⟨some (t.state 0),t.tape 0⟩)
    (inside : ∀ i < length, cut ≤ orientation*t.head i)
    (returns : t.state length=t.state 0)
    (drift : 0 ≤ orientation*t.head length)
    (match_end : ∀ z, cut ≤ orientation*z → (t.tape length).nth z=(t.tape 0).nth z) :
    ¬ N.IsHalting :=
  half_tape_cycle_assigned_rows (known := (·=s)) t positive orientation cut hzero
    (fun q hq => by subst q; exact hone) hprefix hvisit entered inside returns drift match_end

end BlankPrefix

#print axioms BlankPrefix.half_tape_cycle_nonhalting

#print axioms BlankPrefix.half_tape_cycle_one_marked_row

#print axioms BlankPrefix.half_tape_cycle_assigned_rows
