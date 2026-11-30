import BlankPrefix

/-! Exact transfer of the remaining halting time from an empty tape. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def relabel (M : Machine Γ Λ) (e : Λ ≃ Λ) : Machine Γ Λ :=
  fun q a => (M (e.symm q) a).map (fun (r, cmd) => (r.map e,cmd))

def relabelCfg (e : Λ ≃ Λ) (c : Cfg Γ Λ) : Cfg Γ Λ := ⟨c.q.map e,c.tape⟩

def silentFrom [DecidableEq Γ] (M : Machine Γ Λ) (q : Λ) : ℕ → Option Λ
  | 0 => some q
  | n+1 => (silentFrom M q n).bind (silent M)

theorem silentFrom_default [DecidableEq Γ] (M : Machine Γ Λ) (n : ℕ) :
    silentFrom M default n = prefixState M n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [silentFrom,prefixState,ih]

theorem silent_relabel [DecidableEq Γ] (M : Machine Γ Λ) (e : Λ ≃ Λ) (q : Λ) :
    silent (relabel M e) (e q) = (silent M q).map e := by
  simp only [silent,relabel,Equiv.symm_apply_apply]
  cases he : M q default with
  | none => rfl
  | some p =>
    obtain ⟨z,cmd⟩ := p
    cases h : z <;> by_cases hs : cmd.symbol=default <;> simp [hs]

theorem silentFrom_relabel [DecidableEq Γ] (M : Machine Γ Λ) (e : Λ ≃ Λ) (q : Λ) (n : ℕ) :
    silentFrom (relabel M e) (e q) n = (silentFrom M q n).map e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [silentFrom,silentFrom,ih]
    cases he : silentFrom M q n with
    | none => rfl
    | some r => exact silent_relabel M e r

theorem silentFrom_succ_front [DecidableEq Γ] (M : Machine Γ Λ) (q : Λ) (n : ℕ) :
    silentFrom M q (n+1) = (silent M q).bind (fun r => silentFrom M r n) := by
  induction n generalizing q with
  | zero => cases h : silent M q <;> simp [silentFrom,h]
  | succ n ih =>
    have inner (r : Λ) : (silentFrom M r n).bind (silent M)=silentFrom M r (n+1) := rfl
    rw [silentFrom,ih,Option.bind_assoc]
    congr 1

theorem multistep_of_silentFrom [DecidableEq Γ] {M : Machine Γ Λ} {q r : Λ} {n : ℕ}
    (h : silentFrom M q n=some r) : M.multiStep (blankCfg q) n=some (blankCfg r) := by
  induction n generalizing r with
  | zero =>
    have he : q=r := by simpa [silentFrom] using h
    subst r
    rfl
  | succ n ih =>
    rw [silentFrom] at h
    obtain ⟨s,hs,ht⟩ := Option.bind_eq_some_iff.mp h
    rw [Machine.multiStep_succ,ih hs,Option.bind_some]
    exact step_silent ht

private theorem step_relabel (M : Machine Γ Λ) (e : Λ ≃ Λ) (c : Cfg Γ Λ) :
    (relabel M e).step (relabelCfg e c) = (M.step c).map (relabelCfg e) := by
  rcases c with ⟨q,tape⟩
  cases q with
  | none => rfl
  | some q =>
    simp only [Machine.step,relabel,relabelCfg,Option.map_some,Equiv.symm_apply_apply]
    cases he : M q tape.head with
    | none => rfl
    | some pair =>
      obtain ⟨r,⟨a,d⟩⟩ := pair
      rfl

theorem trace_relabel (M : Machine Γ Λ) (e : Λ ≃ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    (relabel M e).multiStep (relabelCfg e c) n = (M.multiStep c n).map (relabelCfg e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.multiStep_succ,Machine.multiStep_succ,ih]
    cases hs : M.multiStep c n with
    | none => rfl
    | some s => exact step_relabel M e s

theorem exact_halt {M : Machine Γ Λ} {s : Cfg Γ Λ}
    (h : ∃ n, M.multiStep s n = none) :
    ∃ m, (∃ c, M.multiStep s m = some c) ∧ M.multiStep s (m+1) = none := by
  classical
  let n := Nat.find h
  have hn : M.multiStep s n = none := Nat.find_spec h
  have hn0 : 0<n := by
    by_contra! hzero
    rw [show n=0 by omega,Machine.multiStep_zero] at hn
    contradiction
  have hprev : M.multiStep s (n-1) ≠ none :=
    Nat.find_min h (by omega : n-1<n)
  rw [show n=n-1+1 by omega] at hn
  exact ⟨n-1,Option.ne_none_iff_exists'.mp hprev,hn⟩

/-- Rebasing at a visited blank configuration removes exactly the elapsed steps. -/
theorem rebase_time [DecidableEq Λ] {M : Machine Γ Λ} {q : Λ} {n : ℕ}
    (hM : M.IsHalting) (h : M.multiStep (Machine.init []) n = some (blankCfg q)) :
    ∃ k : ℕ, M.haltingNumber = (n+k:ℕ) ∧
      (relabel M (Equiv.swap q default)).IsHalting ∧
      (relabel M (Equiv.swap q default)).haltingNumber = k := by
  obtain ⟨T,hT⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  have hT' : M.multiStep (Machine.init []) (T+1) = none := hT
  have hn : n≤T := by
    by_contra! hn
    have he := Machine.multiStep_eq_none_mono hT' (show T+1≤n by omega)
    rw [h] at he
    contradiction
  have hmul (k : ℕ) : M.multiStep (Machine.init []) (n+k) = M.multiStep (blankCfg q) k := by
    rw [multistep_add,h,Option.bind_some]
  have hex : M.multiStep (blankCfg q) (T+1-n) = none := by
    rw [← hmul,show n+(T+1-n)=T+1 by omega]
    exact hT'
  obtain ⟨k,⟨c,hc⟩,hk⟩ := exact_halt ⟨_,hex⟩
  have hnew : relabelCfg (Equiv.swap q default) (blankCfg q : Cfg Γ Λ) =
      Machine.init [] := by simp [relabelCfg,blankCfg,Machine.init]
  have htrace (m : ℕ) : (relabel M (Equiv.swap q default)).multiStep (Machine.init []) m =
      (M.multiStep (blankCfg q) m).map (relabelCfg (Equiv.swap q default)) := by
    rw [← hnew,trace_relabel]
  have hstop : (relabel M (Equiv.swap q default)).multiStep (Machine.init []) (k+1) = none := by
    rw [htrace,hk]
    rfl
  refine ⟨k,?_,(Machine.isHalting_iff_exists_haltsAt _).mpr ⟨k,hstop⟩,?_⟩
  · apply Machine.haltingNumber_def
    · exact ⟨c,(hmul k).trans hc⟩
    · rw [Nat.add_assoc,hmul,hk]
  · exact Machine.haltingNumber_def _ k
      ⟨relabelCfg (Equiv.swap q default) c,by rw [htrace,hc]; rfl⟩ hstop

end BlankPrefix

#print axioms BlankPrefix.rebase_time
