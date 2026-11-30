import Remaining

/-! The first-write-zero branch can be reduced to a restricted first-write-one bound. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

abbrev FiveMachine := Machine (Fin 2) (Fin 5)

def marksFirst (M : FiveMachine) : Prop :=
  ∃ q d, M 0 0 = some (some q,Stmt.write 1 d)

def hasSilentInstruction (M : FiveMachine) : Prop :=
  ∃ q r d, M q 0 = some (some r,Stmt.write 0 d)

/-- Beyond a short terminal prefix, the marked-first continuation lies at the end
of a silent chain of the exact length that was removed. -/
theorem five_write_zero_chain {M : FiveMachine}
    (h0 : M 0 0 = some (some 1,Stmt.write 0 Dir.right)) (hM : M.IsHalting) :
    M.haltingNumber ≤ 5 ∨
      ∃ (M' : FiveMachine) (j k : ℕ), 1 ≤ j ∧ j ≤ 4 ∧
        M'.IsHalting ∧ marksFirst M' ∧ hasSilentInstruction M' ∧ (∃ q : Fin 5, silentFrom M' q j = some 0) ∧
        M'.haltingNumber = k ∧ M.haltingNumber = (j+k:ℕ) := by
  by_cases hs : M.haltingNumber ≤ 5
  · exact Or.inl hs
  right
  obtain ⟨j,hj,q,hprefix,hexit,htrace⟩ := exists_first_exit hM
  have hj4 : j ≤ 4 := by rw [Fintype.card_fin] at hj; omega
  have hj1 : 1 ≤ j := by
    by_contra! hn
    have hj0 : j=0 := by omega
    have hq0 : q=0 := by simpa [hj0,prefixState] using hprefix.symm
    subst q
    change silent M 0 = none at hexit
    simp [silent,show (default : Fin 2) = 0 from rfl,h0] at hexit
  cases hq : M q 0 with
  | none =>
    have hstop : M.multiStep (Machine.init []) (j+1) = none := by
      rw [Machine.multiStep_succ,htrace,Option.bind_some]
      change (M q 0).map _ = none
      rw [hq]
      rfl
    exfalso
    apply hs
    rw [Machine.haltingNumber_def M j ⟨_,htrace⟩ hstop]
    exact_mod_cast (show j ≤ 5 by omega)
  | some pair =>
    obtain ⟨r,⟨a,d⟩⟩ := pair
    cases r with
    | none =>
      let s : Cfg (Fin 2) (Fin 5) := ⟨none,((Tape.mk₁ []).write a).move d⟩
      have ht : M.multiStep (Machine.init []) (j+1) = some s := by
        rw [Machine.multiStep_succ,htrace,Option.bind_some]
        change (M q 0).map _ = some s
        rw [hq]
        rfl
      have hstop : M.multiStep (Machine.init []) ((j+1)+1) = none := by
        rw [Machine.multiStep_succ,ht]
        rfl
      exfalso
      apply hs
      rw [Machine.haltingNumber_def M (j+1) ⟨s,ht⟩ hstop]
      exact_mod_cast (show j+1 ≤ 5 by omega)
    | some r =>
      have hmark : a=1 := by
        fin_cases a
        · simp [silent,show (default : Fin 2) = 0 from rfl,hq] at hexit
        · rfl
      subst a
      let e : Fin 5 ≃ Fin 5 := Equiv.swap q 0
      obtain ⟨k,hold,hh,hnew⟩ := rebase_time hM htrace
      have he0 : e.symm 0 = q := by simp [e,Equiv.symm_swap]
      refine ⟨relabel M e,j,k,hj1,hj4,hh,?_,?_,?_,hnew,hold⟩
      · exact ⟨e r,d,by simp [relabel,he0,hq]⟩
      · exact ⟨e 0,e 1,Dir.right,by simp [relabel,h0]⟩
      · refine ⟨e 0,?_⟩
        rw [silentFrom_relabel,show (0:Fin 5)=default by rfl,silentFrom_default,hprefix]
        simp [e]

/-- A halting write-zero machine terminates within five steps or reduces to a
marked-first machine that retains a silent instruction. -/
theorem five_write_zero_decomposition {M : FiveMachine}
    (h0 : M 0 0 = some (some 1,Stmt.write 0 Dir.right)) (hM : M.IsHalting) :
    M.haltingNumber ≤ 5 ∨
      ∃ (M' : FiveMachine) (j k : ℕ), 1 ≤ j ∧ j ≤ 4 ∧ M'.IsHalting ∧
        marksFirst M' ∧ hasSilentInstruction M' ∧
        M'.haltingNumber = k ∧ M.haltingNumber = (j+k:ℕ) := by
  rcases five_write_zero_chain h0 hM with h5 | ⟨M',j,k,hj1,hj4,hh,hm,hsi,_,hk,he⟩
  · exact Or.inl h5
  · exact Or.inr ⟨M',j,k,hj1,hj4,hh,hm,hsi,hk,he⟩

/-- A uniform bound on the marked continuations gives a bound on the write-zero branch. -/
theorem five_write_zero_bound (N : ℕ) (hN : 1 ≤ N)
    (h : ∀ M : FiveMachine, M.IsHalting → marksFirst M → hasSilentInstruction M →
      M.haltingNumber ≤ (N:ℕ))
    {M : FiveMachine} (h0 : M 0 0 = some (some 1,Stmt.write 0 Dir.right)) (hM : M.IsHalting) :
    M.haltingNumber ≤ (N+4:ℕ) := by
  rcases five_write_zero_decomposition h0 hM with h5 | ⟨M',j,k,hj1,hj4,hh,hm,hs,hk,he⟩
  · exact h5.trans (by exact_mod_cast (show 5 ≤ N+4 by omega))
  · have hb := h M' hh hm hs
    rw [hk] at hb
    have hkn : k ≤ N := by exact_mod_cast hb
    rw [he]
    exact_mod_cast (show j+k ≤ N+4 by omega)

theorem five_write_zero_47176870
    (h : ∀ M : FiveMachine, M.IsHalting → marksFirst M → hasSilentInstruction M →
      M.haltingNumber ≤ 47176866)
    {M : FiveMachine} (h0 : M 0 0 = some (some 1,Stmt.write 0 Dir.right)) (hM : M.IsHalting) :
    M.haltingNumber ≤ 47176870 :=
  five_write_zero_bound 47176866 (by decide) h h0 hM

end BlankPrefix

#print axioms BlankPrefix.five_write_zero_decomposition
#print axioms BlankPrefix.five_write_zero_bound
#print axioms BlankPrefix.five_write_zero_47176870
#print axioms BlankPrefix.five_write_zero_chain
