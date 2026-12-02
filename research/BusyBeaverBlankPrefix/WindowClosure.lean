import HalfTapeCycle

/-! A closed finite set of local tape windows certifies nonhalting. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

abbrev LocalWindow (Γ : Type*) (r : ℕ) := Fin (2*r+1) → Γ

def windowOf (r : ℕ) (T : Tape Γ) : LocalWindow Γ r :=
  fun i => T.nth ((i.val:ℤ)-(r:ℤ))

def windowHead (r : ℕ) : Fin (2*r+1) := ⟨r,by omega⟩

/-- The entering edge cell is free. Every overlapping cell is determined. -/
def WindowStep {r : ℕ} (cmd : Stmt Γ) (w v : LocalWindow Γ r) : Prop :=
  ∀ i j : Fin (2*r+1), (j.val:ℤ)=(i.val:ℤ)+displacement cmd.dir →
    v i = if j.val=r then cmd.symbol else w j

theorem actual_window_step (r : ℕ) (T : Tape Γ) (cmd : Stmt Γ) :
    WindowStep cmd (windowOf r T) (windowOf r ((T.write cmd.symbol).move cmd.dir)) := by
  intro i j hij
  have hmove (U : Tape Γ) (d : Dir) (z : ℤ) :
      (U.move d).nth z = U.nth (z+displacement d) := by
    cases d
    · simpa only [displacement,sub_eq_add_neg] using Tape.move_left_nth U z
    · exact Tape.move_right_nth U z
  simp only [windowOf,hmove,Tape.write_nth]
  rw [show (i.val:ℤ)-r+displacement cmd.dir=(j.val:ℤ)-r by omega]
  by_cases hj : j.val=r
  · simp [hj]
  · rw [if_neg hj,if_neg (by omega)]

/-- Closure under both possible edge symbols provides an infinite running path. -/
theorem closed_windows_nonhalting {M : Machine Γ Λ} {r start : ℕ}
    (P : Λ → LocalWindow Γ r → Prop) {q : Λ} {T : Tape Γ}
    (entered : M.multiStep (Machine.init []) start=some ⟨some q,T⟩)
    (initial : P q (windowOf r T))
    (closed : ∀ q w, P q w → ∃ s cmd,
      M q (w (windowHead r))=some (some s,cmd) ∧ ∀ v, WindowStep cmd w v → P s v) :
    ¬ M.IsHalting := by
  have survives (k : ℕ) : ∃ s U, M.multiStep (Machine.init []) (start+k)=some ⟨some s,U⟩ ∧
      P s (windowOf r U) := by
    induction k with
    | zero => exact ⟨q,T,by simpa using entered,initial⟩
    | succ k ih =>
      obtain ⟨s,U,ht,hp⟩ := ih
      obtain ⟨v,cmd,hcmd,hn⟩ := closed s _ hp
      have he : windowOf r U (windowHead r)=U.head := by simp [windowOf,windowHead]
      rw [he] at hcmd
      refine ⟨v,(U.write cmd.symbol).move cmd.dir,?_,hn _ (actual_window_step r U cmd)⟩
      rw [← Nat.add_assoc,Machine.multiStep_succ,ht,Option.bind_some]
      cases cmd
      simp [Machine.step,hcmd]
  intro hh
  obtain ⟨n,hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hh
  obtain ⟨s,U,h,_⟩ := survives (n+1)
  have hz := Machine.multiStep_eq_none_mono hn (show n+1 ≤ start+(n+1) by omega)
  rw [h] at hz
  contradiction

/-- The finite prefix and all future window steps can use any specified set of marked rows. -/
theorem closed_windows_assigned_rows {M N : FiveMachine} {known : Fin 5 → Prop}
    (hzero : ∀ q, M q 0=N q 0) (hone : ∀ q, known q → M q 1=N q 1)
    {r start : ℕ} {q : Fin 5} {T : Tape (Fin 2)}
    (P : Fin 5 → LocalWindow (Fin 2) r → Prop)
    (hvisit : ∀ i < start, ∀ q T, M.multiStep (Machine.init []) i=some ⟨some q,T⟩ →
      T.head=0 ∨ known q)
    (entered : M.multiStep (Machine.init []) start=some ⟨some q,T⟩)
    (initial : P q (windowOf r T))
    (closed : ∀ q w, P q w → (w (windowHead r)=0 ∨ known q) ∧ ∃ s cmd,
      M q (w (windowHead r))=some (some s,cmd) ∧ ∀ v, WindowStep cmd w v → P s v) :
    ¬ N.IsHalting := by
  have hprefix := same_run_assigned_rows hzero hone hvisit start le_rfl
  apply closed_windows_nonhalting P (hprefix.trans entered) initial
  intro state w hw
  obtain ⟨hk,s,cmd,hr,hs⟩ := closed state w hw
  exact ⟨s,cmd,(agree_on_assigned_rows hzero hone hk).symm.trans hr,hs⟩

end BlankPrefix

#print axioms BlankPrefix.actual_window_step
#print axioms BlankPrefix.closed_windows_nonhalting

#print axioms BlankPrefix.closed_windows_assigned_rows
