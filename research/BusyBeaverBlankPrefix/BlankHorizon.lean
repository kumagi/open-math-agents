import TraceGeneration

/-! A 25-step blank-read certificate for any five-state machine. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

private theorem trace_lipschitz {M : FiveMachine} (t : BlankTrace M) (a b : ℕ) :
    |t.position a-t.position b| ≤ (a:ℤ)+b-2*min (a:ℤ) b := by
  have inc (a d : ℕ) : |t.position (a+d)-t.position a| ≤ (d:ℤ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a+(d+1)=a+d+1 by omega,t.move,Nat.cast_succ]
      have hdir : |displacement (t.direction (a+d))|=1 := by
        cases t.direction (a+d) <;> decide
      have h := abs_add_le (t.position (a+d)-t.position a)
        (displacement (t.direction (a+d)))
      rw [hdir] at h
      rw [show t.position (a+d)+displacement (t.direction (a+d))-t.position a=
        t.position (a+d)-t.position a+displacement (t.direction (a+d)) by ring]
      linarith
  by_cases hab : a≤b
  · have hh := inc a (b-a)
    rw [show a+(b-a)=b by omega,Nat.cast_sub hab,abs_sub_comm] at hh
    rw [min_eq_left (by exact_mod_cast hab)]
    linarith
  · have hba : b≤a := by omega
    have hh := inc b (a-b)
    rw [show b+(a-b)=a by omega,Nat.cast_sub hba] at hh
    rw [min_eq_right (by exact_mod_cast hba)]
    linarith

private theorem small_shift {x y D : ℤ} {k : ℕ} (hd : D≠0) (hb : |x-y| ≤ 4)
    (hxy : x=y+(k:ℤ)*D) : k≤4 := by
  have hp : (1:ℤ) ≤ |D| := by
    have := abs_pos.mpr hd
    omega
  have hk : (0:ℤ) ≤ k := by positivity
  have hl : (k:ℤ)≤(k:ℤ)*|D| := by
    simpa using (mul_le_mul_of_nonneg_left hp hk)
  rw [show x-y=(k:ℤ)*D by linarith,abs_mul,abs_of_nonneg hk] at hb
  exact_mod_cast hl.trans hb

/-- Twenty-five collision-free blank-read positions suffice for nonhalting. -/
theorem no_halt_of_blank_horizon {M : FiveMachine} (h : (walk (blankSuccessor M) 0 5).isSome)
    (hsafe : ∀ i j, i < j → j < 25 → (graphTrace M h).symbol i=1 →
      (graphTrace M h).position i≠(graphTrace M h).position j) : ¬ M.IsHalting := by
  let t := graphTrace M h
  obtain ⟨u,hu⟩ := graphTrace_repeats h
  apply periodicBlankTrace_nonhalting t u
  · intro i j hij hj hs
    exact hsafe i j hij (by omega) hs
  · intro i r k hi hr hs hxy
    let l := if u.drift=0 then 0 else k
    have hl : l ≤ 4 := by
      dsimp [l]
      split
      · decide
      · rename_i hd
        apply small_shift hd ?_ hxy
        have hh := trace_lipschitz t i (u.preperiod+r)
        omega
    have he : t.position (u.preperiod+l*u.period+r)=
        t.position (u.preperiod+r)+(l:ℤ)*u.drift := u.position_at l r hr
    have hp : t.position (u.preperiod+l*u.period+r)=t.position i := by
      rw [he,hxy]
      dsimp [l]
      split <;> simp_all
    have hmul : l*u.period ≤ 4*5 := Nat.mul_le_mul hl (by omega)
    exact hsafe i (u.preperiod+l*u.period+r) (by omega) (by omega) hs hp.symm
  · intro r s k hr hs hk hm hxy
    let l := if u.drift=0 then (if r<s then 0 else 1) else k
    have hl : l ≤ 4 := by
      dsimp [l]
      split
      · split <;> decide
      · rename_i hd
        apply small_shift hd ?_ hxy
        have hh := trace_lipschitz t (u.preperiod+r) (u.preperiod+s)
        omega
    have hls : 0 < l ∨ r < s := by
      dsimp [l]
      by_cases hd : u.drift=0
      · rw [if_pos hd]
        split <;> omega
      · rwa [if_neg hd]
    have hlater : u.preperiod+r < u.preperiod+l*u.period+s := by
      rcases hls with hpos|hlt
      · have hm := Nat.mul_le_mul_right u.period (show 1≤l by omega)
        rw [one_mul] at hm
        omega
      · omega
    have he : t.position (u.preperiod+l*u.period+s)=
        t.position (u.preperiod+s)+(l:ℤ)*u.drift := u.position_at l s hs
    have hp : t.position (u.preperiod+l*u.period+s)=t.position (u.preperiod+r) := by
      rw [he,hxy]
      dsimp [l]
      split <;> simp_all
    have hmul : l*u.period ≤ 4*5 := Nat.mul_le_mul hl (by omega)
    exact hsafe (u.preperiod+r) (u.preperiod+l*u.period+s) hlater (by omega) hm hp.symm

end BlankPrefix

#print axioms BlankPrefix.no_halt_of_blank_horizon
