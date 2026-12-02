import PruneMarkedOps

/-! Transfer a finite halt or a repeated configuration to every matching completion. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- The model's tape is determined by all its head-relative cells. -/
theorem tape_eq_of_nth {a b : Tape Γ} (h : ∀ i, a.nth i=b.nth i) : a=b := by
  obtain ⟨x,L,R⟩ := a
  obtain ⟨y,L',R'⟩ := b
  have h0 : x=y := h 0
  have hL : L=L' := ListBlank.ext fun i => h (Int.negSucc i)
  have hR : R=R' := ListBlank.ext fun i => h (Int.ofNat (i+1))
  subst y L' R'
  rfl

/-- A finite run depends only on the instructions it consults. -/
theorem same_observed_run {M N : Machine Γ Λ} {start : Cfg Γ Λ} {fuel : ℕ}
    (h : ∀ (i : ℕ), i < fuel → ∀ q T, M.multiStep start i=some ⟨some q,T⟩ →
      M q T.head=N q T.head) :
    ∀ n, n≤fuel → N.multiStep start n=M.multiStep start n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.multiStep_succ,Machine.multiStep_succ,ih (by omega)]
    cases hc : M.multiStep start n with
    | none => rfl
    | some cfg =>
      obtain ⟨q,tape⟩ := cfg
      cases q with
      | none => rfl
      | some q =>
        have he := h n (by omega) q tape hc
        simp [Machine.step,he]

/-- Revisiting the same configuration at distinct times certifies nonhalting. -/
theorem repeated_cfg_nonhalting {M : Machine Γ Λ} {a b : ℕ} {c : Cfg Γ Λ}
    (hab : a < b) (ha : M.multiStep (Machine.init []) a=some c)
    (hb : M.multiStep (Machine.init []) b=some c) : ¬ M.IsHalting := by
  let p := b-a
  have hp : 0 < p := by dsimp [p]; omega
  have hr : M.multiStep c p=some c := by
    rw [show b=a+p by dsimp [p]; omega,multistep_add,ha,Option.bind_some] at hb
    exact hb
  have hc (k : ℕ) : M.multiStep (Machine.init []) (a+k*p)=some c := by
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,multistep_add,ih,Option.bind_some,hr]
  intro hh
  obtain ⟨n,hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hh
  have hle : n+1≤a+(n+1)*p :=
    (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)
  have hstop : M.multiStep (Machine.init []) (a+(n+1)*p)=none :=
    Machine.multiStep_eq_none_mono hn hle
  rw [hc] at hstop
  contradiction


theorem agree_on_assigned_rows {M N : FiveMachine} {known : Fin 5 → Prop}
    (hzero : ∀ q, M q 0=N q 0) (hone : ∀ q, known q → M q 1=N q 1)
    {q : Fin 5} {a : Fin 2} (h : a=0 ∨ known q) :
    M q a=N q a := by
  rcases h with h0|hq
  · simpa only [h0] using hzero q
  · by_cases hb : a=1
    · simpa only [hb] using hone q hq
    · simpa only [head_zero hb] using hzero q

/-- A run restricted to assigned rows survives every completion of the remaining rows. -/
theorem same_run_assigned_rows {M N : FiveMachine} {known : Fin 5 → Prop} {fuel : ℕ}
    (hzero : ∀ q, M q 0=N q 0) (hone : ∀ q, known q → M q 1=N q 1)
    (hvisit : ∀ i < fuel, ∀ q T, M.multiStep (Machine.init []) i=some ⟨some q,T⟩ →
      T.head=0 ∨ known q) :
    ∀ n ≤ fuel, N.multiStep (Machine.init []) n=M.multiStep (Machine.init []) n := by
  apply same_observed_run
  intro i hi q T ht
  exact agree_on_assigned_rows hzero hone (hvisit i hi q T ht)

/-- Assigned rows determine any exact halt observed before consulting another row. -/
theorem finite_halt_assigned_rows {M N : FiveMachine} {known : Fin 5 → Prop} {n : ℕ}
    (hzero : ∀ q, M q 0=N q 0) (hone : ∀ q, known q → M q 1=N q 1)
    (hvisit : ∀ i < n+1, ∀ q T, M.multiStep (Machine.init []) i=some ⟨some q,T⟩ →
      T.head=0 ∨ known q)
    (hat : ∃ cfg, M.multiStep (Machine.init []) n=some cfg)
    (hstop : M.multiStep (Machine.init []) (n+1)=none) :
    N.haltingNumber=n := by
  have hsame := same_run_assigned_rows hzero hone hvisit
  apply Machine.haltingNumber_def
  · rw [hsame n (Nat.le_succ n)]
    exact hat
  · rw [hsame (n+1) le_rfl]
    exact hstop

/-- A repeated configuration reached using assigned rows gives a cycle in every completion. -/
theorem exact_cycle_assigned_rows {M N : FiveMachine} {known : Fin 5 → Prop} {a b : ℕ}
    (hzero : ∀ q, M q 0=N q 0) (hone : ∀ q, known q → M q 1=N q 1)
    (hvisit : ∀ i < b, ∀ q T, M.multiStep (Machine.init []) i=some ⟨some q,T⟩ →
      T.head=0 ∨ known q)
    {cfg : Cfg (Fin 2) (Fin 5)} (hab : a < b)
    (ha : M.multiStep (Machine.init []) a=some cfg)
    (hb : M.multiStep (Machine.init []) b=some cfg) : ¬ N.IsHalting := by
  have hsame := same_run_assigned_rows hzero hone hvisit
  exact repeated_cfg_nonhalting hab ((hsame a hab.le).trans ha) ((hsame b le_rfl).trans hb)

/-- Runs that have used at most one marked row transfer to every such completion. -/
theorem same_run_one_marked_row {M N : FiveMachine} {s : Fin 5} {fuel : ℕ}
    (hzero : ∀ q, M q 0=N q 0) (hone : M s 1=N s 1)
    (hvisit : ∀ i < fuel, ∀ q T, M.multiStep (Machine.init []) i=some ⟨some q,T⟩ →
      T.head=0 ∨ q=s) :
    ∀ n ≤ fuel, N.multiStep (Machine.init []) n=M.multiStep (Machine.init []) n :=
  same_run_assigned_rows (known := (·=s)) hzero (fun q hq => by
    subst q
    exact hone) hvisit

end BlankPrefix

#print axioms BlankPrefix.tape_eq_of_nth
#print axioms BlankPrefix.same_observed_run
#print axioms BlankPrefix.repeated_cfg_nonhalting
#print axioms BlankPrefix.same_run_one_marked_row

#print axioms BlankPrefix.finite_halt_assigned_rows
#print axioms BlankPrefix.exact_cycle_assigned_rows
