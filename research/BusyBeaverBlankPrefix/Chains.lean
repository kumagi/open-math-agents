import Five

/-! The rebased machine retains the entire silent chain leading into its start. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

/-- Exact write-zero bound from the four possible lengths of the incoming silent chain. -/
theorem five_bound_from_chains {N : ℕ} (hN : 5 ≤ N)
    (h : ∀ M : FiveMachine, M.IsHalting → marksFirst M →
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 → (∃ q : Fin 5, silentFrom M q j=some 0) →
        M.haltingNumber ≤ (N-j:ℕ))
    {M : FiveMachine} (h0 : M 0 0=some (some 1,Stmt.write 0 Dir.right)) (hM : M.IsHalting) :
    M.haltingNumber ≤ (N:ℕ) := by
  rcases five_write_zero_chain h0 hM with h5 | ⟨M',j,k,hj1,hj4,hh,hm,_,hchain,hk,he⟩
  · exact h5.trans (by exact_mod_cast hN)
  · have hb := h M' hh hm j hj1 hj4 hchain
    rw [hk] at hb
    have hkn : k ≤ N-j := by exact_mod_cast hb
    rw [he]
    exact_mod_cast (show j+k ≤ N by omega)

private def opposite : Dir → Dir
  | .left => .right
  | .right => .left

private def reflect (M : FiveMachine) : FiveMachine :=
  fun q a => (M q a).map fun (r,cmd) => (r,Stmt.write cmd.symbol (opposite cmd.dir))

private def reflectCfg (c : Cfg (Fin 2) (Fin 5)) : Cfg (Fin 2) (Fin 5) :=
  ⟨c.q,⟨c.tape.head,c.tape.right,c.tape.left⟩⟩

private theorem reflect_step (M : FiveMachine) (c : Cfg (Fin 2) (Fin 5)) :
    (reflect M).step (reflectCfg c) = (M.step c).map reflectCfg := by
  rcases c with ⟨q,⟨a,L,R⟩⟩
  cases q with
  | none => rfl
  | some q =>
    simp only [Machine.step,reflectCfg,reflect]
    cases he : M q a with
    | none => rfl
    | some p =>
      obtain ⟨r,⟨b,d⟩⟩ := p
      cases d <;> rfl

private theorem reflect_trace (M : FiveMachine) (n : ℕ) :
    (reflect M).multiStep (Machine.init []) n =
      (M.multiStep (Machine.init []) n).map reflectCfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.multiStep_succ,Machine.multiStep_succ,ih]
    cases he : M.multiStep (Machine.init []) n with
    | none => rfl
    | some c => exact reflect_step M c

private theorem bound_either_direction {N : ℕ}
    (h : ∀ M : FiveMachine, M 0 0=some (some 1,Stmt.write 0 Dir.right) →
      M.IsHalting → M.haltingNumber ≤ (N:ℕ))
    {M : FiveMachine} {d : Dir} (h0 : M 0 0=some (some 1,Stmt.write 0 d))
    (hM : M.IsHalting) : M.haltingNumber ≤ (N:ℕ) := by
  cases d with
  | right => exact h M h0 hM
  | left =>
    have hstart : reflect M 0 0=some (some 1,Stmt.write 0 Dir.right) := by
      simp [reflect,h0,opposite]
    obtain ⟨n,hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
    obtain ⟨k,⟨c,hc⟩,hk⟩ := exact_halt ⟨n+1,hn⟩
    have hR : (reflect M).multiStep (Machine.init []) (k+1)=none := by
      rw [reflect_trace,hk]
      rfl
    have hRk : (reflect M).multiStep (Machine.init []) k=some (reflectCfg c) := by
      rw [reflect_trace,hc]
      rfl
    rw [Machine.haltingNumber_def M k ⟨c,hc⟩ hk,
      ← Machine.haltingNumber_def (reflect M) k ⟨_,hRk⟩ hR]
    exact h (reflect M) hstart ((Machine.isHalting_iff_exists_haltsAt _).mpr ⟨k,hR⟩)

private theorem silent_instruction {M : FiveMachine} {p r : Fin 5}
    (hs : silent M p=some r) : ∃ d, M p 0=some (some r,Stmt.write 0 d) := by
  change (M p 0).bind (fun q => if q.2.symbol=0 then q.1 else none)=some r at hs
  cases h : M p 0 with
  | none => simp [h] at hs
  | some entry =>
    obtain ⟨q,⟨b,d⟩⟩ := entry
    rw [h] at hs
    by_cases hb : b=0
    · subst b
      simp at hs
      subst q
      exact ⟨d,rfl⟩
    · simp [hb] at hs

private theorem rebase_two {p r : Fin 5} (hne : r≠p) :
    ∃ e : Fin 5 ≃ Fin 5, e p=0 ∧ e r=1 := by
  let f := Equiv.swap p (0:Fin 5)
  have hfp : f p=0 := by simp [f]
  have hfr : f r≠0 := fun h => hne (f.injective (h.trans hfp.symm))
  let g := Equiv.swap (f r) (1:Fin 5)
  refine ⟨f.trans g,?_,?_⟩
  · change g (f p)=0
    rw [hfp]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hfr) (by decide)
  · change g (f r)=1
    simp [g]

/-- An incoming silent chain can be prepended by relabeling and reflection.
Thus the four chain bounds are necessary for the corresponding write-zero bound. -/
theorem chain_bounds_from_five {N : ℕ}
    (h : ∀ M : FiveMachine, M 0 0=some (some 1,Stmt.write 0 Dir.right) →
      M.IsHalting → M.haltingNumber ≤ (N:ℕ))
    (M : FiveMachine) (hM : M.IsHalting) (hm : marksFirst M)
    (j : ℕ) (hj : 1≤j) (hc : ∃ p : Fin 5, silentFrom M p j=some 0) :
    M.haltingNumber ≤ (N-j:ℕ) := by
  obtain ⟨p,hp⟩ := hc
  have hstart : silent M 0=none := by
    obtain ⟨r,d,hr⟩ := hm
    simp [silent,show (default : Fin 2)=0 by rfl,hr]
  obtain ⟨r,hr⟩ : ∃ r : Fin 5, silent M p=some r := by
    have he : j=(j-1)+1 := by omega
    rw [he,silentFrom_succ_front] at hp
    obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp hp
    exact ⟨r,hr⟩
  have hp0 : p≠0 := by
    rintro rfl
    rw [hstart] at hr
    contradiction
  have hrp : r≠p := by
    rintro rfl
    have he (n : ℕ) : silentFrom M r n=some r := by
      induction n with
      | zero => rfl
      | succ n ih => simp [silentFrom,ih,hr]
    rw [he] at hp
    exact hp0 (Option.some.inj hp)
  obtain ⟨d,hd⟩ := silent_instruction hr
  obtain ⟨e,hep,her⟩ := rebase_two hrp
  have hpre : M.multiStep (blankCfg p) j=some (Machine.init []) :=
    multistep_of_silentFrom hp
  obtain ⟨t,ht⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  obtain ⟨k,⟨c,hck⟩,hk⟩ := exact_halt ⟨t+1,ht⟩
  let M' := relabel M e
  have hs' : M' 0 0=some (some 1,Stmt.write 0 d) := by
    have he0 : e.symm 0=p := by rw [← hep,Equiv.symm_apply_apply]
    simp [M',relabel,he0,hd,her]
  have hinit : relabelCfg e (blankCfg p : Cfg (Fin 2) (Fin 5))=Machine.init [] := by
    simp [relabelCfg,blankCfg,Machine.init,hep]
  have htrace (n : ℕ) : M'.multiStep (Machine.init []) (j+n) =
      (M.multiStep (Machine.init []) n).map (relabelCfg e) := by
    calc
      M'.multiStep (Machine.init []) (j+n) =
          (M.multiStep (blankCfg p) (j+n)).map (relabelCfg e) := by
        simpa only [M',hinit] using trace_relabel M e (blankCfg p) (j+n)
      _ = _ := by rw [multistep_add,hpre,Option.bind_some]
  have hc' : M'.multiStep (Machine.init []) (j+k)=some (relabelCfg e c) := by
    rw [htrace,hck]
    rfl
  have hk' : M'.multiStep (Machine.init []) (j+k+1)=none := by
    rw [Nat.add_assoc,htrace,hk]
    rfl
  have hh := bound_either_direction h hs'
    ((Machine.isHalting_iff_exists_haltsAt _).mpr ⟨j+k,hk'⟩)
  rw [Machine.haltingNumber_def M' (j+k) ⟨_,hc'⟩ hk'] at hh
  have hNat : j+k≤N := by exact_mod_cast hh
  rw [Machine.haltingNumber_def M k ⟨c,hck⟩ hk]
  exact_mod_cast (show k≤N-j by omega)

/-- The write-zero upper bound is equivalent to the four incoming-chain bounds. -/
theorem five_bounds_iff_chains (N : ℕ) (hN : 5≤N) :
    (∀ M : FiveMachine, M 0 0=some (some 1,Stmt.write 0 Dir.right) →
      M.IsHalting → M.haltingNumber ≤ (N:ℕ)) ↔
    (∀ M : FiveMachine, M.IsHalting → marksFirst M →
      ∀ j : ℕ, 1≤j → j≤4 → (∃ q : Fin 5, silentFrom M q j=some 0) →
        M.haltingNumber ≤ (N-j:ℕ)) := by
  constructor
  · intro h M hM hm j hj _ hchain
    exact chain_bounds_from_five h M hM hm j hj hchain
  · intro h M h0 hM
    exact five_bound_from_chains hN h h0 hM

end BlankPrefix

#print axioms BlankPrefix.five_bound_from_chains
#print axioms BlankPrefix.chain_bounds_from_five
#print axioms BlankPrefix.five_bounds_iff_chains
