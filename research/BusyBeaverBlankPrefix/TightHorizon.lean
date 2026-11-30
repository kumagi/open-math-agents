import BlankHorizon

/-! The exact first-revisit horizon for the write-zero first instruction. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

private theorem keeps_side {M : FiveMachine} (t : BlankTrace M) (z : ℤ)
    {a b : ℕ} (hab : a ≤ b) (hfree : ∀ n, a ≤ n → n ≤ b → t.position n≠z) :
    (z < t.position a ↔ z < t.position b) := by
  obtain ⟨d,rfl⟩ : ∃ d, b=a+d := ⟨b-a,by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have he := ih (by omega) (fun n hn hl => hfree n hn (by omega))
    have ha := hfree (a+d) (by omega) (by omega)
    have hb := hfree (a+d+1) (by omega) (by omega)
    rw [he]
    have hm := t.move (a+d)
    change z < t.position (a+d) ↔ z < t.position (a+d+1)
    cases hdir : t.direction (a+d) <;> simp only [hdir,displacement] at hm <;> omega

private theorem step_parity {M : FiveMachine} (t : BlankTrace M) (a d : ℕ) :
    (t.position (a+d)-t.position a-(d:ℤ))%2=0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    change (t.position (a+d+1)-t.position a-((d+1:ℕ):ℤ))%2=0
    rw [t.move,Nat.cast_succ]
    cases t.direction (a+d) <;> simp only [displacement] <;> omega

private theorem shift_position {M : FiveMachine} {t : BlankTrace M}
    (u : PeriodicBlankTrace t) {a : ℕ} (ha : u.preperiod ≤ a) (k : ℕ) :
    t.position (a+k*u.period)=t.position a+(k:ℤ)*u.drift := by
  obtain ⟨l,r,hr,rfl⟩ : ∃ l r, r < u.period ∧ a=u.preperiod+l*u.period+r := by
    have hd := Nat.mod_add_div (a-u.preperiod) u.period
    rw [Nat.mul_comm u.period] at hd
    exact ⟨(a-u.preperiod)/u.period,(a-u.preperiod)%u.period,
      Nat.mod_lt _ u.period_pos,by omega⟩
  rw [show u.preperiod+l*u.period+r+k*u.period=u.preperiod+(l+k)*u.period+r by
    rw [Nat.add_mul]; omega,u.position_at _ r hr,u.position_at _ r hr,Nat.cast_add]
  ring

private theorem side_excludes_shift {x z D : ℤ} (k : ℕ) (hx : x≠z) (hd : D≠0)
    (hside : (z < x ↔ 0 < D)) : z≠x+(k:ℤ)*D := by
  have hk : (0:ℤ) ≤ k := by positivity
  by_cases hp : 0 < D
  · have hm := mul_nonneg hk hp.le
    have hs := hside.mpr hp
    omega
  · have hm := mul_nonpos_of_nonneg_of_nonpos hk (by omega : D ≤ 0)
    have hs : ¬z < x := fun h => hp (hside.mp h)
    omega

/-- Nine positions suffice once the initial symbol written is zero. -/
theorem no_halt_of_nine_blank_positions {M : FiveMachine}
    (h : (walk (blankSuccessor M) 0 5).isSome) (hzero : (graphTrace M h).symbol 0=0)
    (hsafe : ∀ i j, i < j → j < 9 → (graphTrace M h).symbol i=1 →
      (graphTrace M h).position i≠(graphTrace M h).position j) : ¬ M.IsHalting := by
  let t := graphTrace M h
  obtain ⟨u,hu⟩ := graphTrace_repeats h
  have hup : 0 < u.period := u.period_pos
  apply periodicBlankTrace_nonhalting t u
  · intro i j hij hj hm
    exact hsafe i j hij (by omega) hm
  · intro i r k hi hr hmark hcollision
    let μ := u.preperiod
    let p := u.period
    let z := t.position i
    have hμp : μ+p ≤ 5 := hu
    have hip : i < μ := hi
    have hp : 0 < p := hup
    have hrp : r < p := hr
    have hi0 : 0 < i := by
      by_contra! he
      have hz : i=0 := by omega
      subst i
      exact (by decide : (0:Fin 2)≠1) (hzero.symm.trans hmark)
    let n := μ+(μ-i)*p
    have hn : n ≤ 8 := by
      have hb := Nat.mul_le_mul (show μ-i ≤ μ-1 by omega) (show p ≤ 5-μ by omega)
      have hc : μ=2 ∨ μ=3 ∨ μ=4 := by omega
      dsimp only [n]
      rcases hc with hc|hc|hc <;> simp only [hc] at hb ⊢ <;> norm_num at hb <;> omega
    have ht : μ ≤ n := Nat.le_add_right _ _
    have havoid : t.position n≠z := (hsafe i n (by omega) (by omega) hmark).symm
    have hside (j : ℕ) (hlo : μ ≤ j) (hhi : j ≤ 8) :
        (z < t.position μ ↔ z < t.position j) :=
      keeps_side t z hlo (fun m hm hml => (hsafe i m (by omega) (by omega) hmark).symm)
    have hbase : t.position (μ+r)≠z := (hsafe i (μ+r) (by omega) (by omega) hmark).symm
    have hs := hside (μ+r) (by omega) (by omega)
    have hsn := hside n ht hn
    have hshift : t.position n=t.position μ+((μ-i:ℕ):ℤ)*u.drift :=
      shift_position u (show u.preperiod ≤ μ from le_rfl) (μ-i)
    have hdist := trace_lipschitz t i μ
    rw [min_eq_left (by exact_mod_cast hip.le)] at hdist
    have hrange := abs_le.mp hdist
    have hk : (0:ℤ) ≤ k := by positivity
    have hkl : (0:ℤ) ≤ ((μ-i:ℕ):ℤ) := by positivity
    have hsub : ((μ-i:ℕ):ℤ)=(μ:ℤ)-i := Nat.cast_sub hip.le
    change z=t.position (μ+r)+(k:ℤ)*u.drift at hcollision
    change -( (i:ℤ)+μ-2*i) ≤ z-t.position μ ∧
      z-t.position μ ≤ (i:ℤ)+μ-2*i at hrange
    by_cases hpos : z < t.position μ
    · have hb := hs.mp hpos
      have hd : u.drift ≤ -1 := by
        by_contra! hh
        have hm := mul_nonneg hk (by omega : 0 ≤ u.drift)
        omega
      have hm := mul_le_mul_of_nonneg_left hd hkl
      have hx := hsn.mp hpos
      rw [mul_neg_one] at hm
      omega
    · have hb : ¬ z < t.position (μ+r) := fun hh => hpos (hs.mpr hh)
      have hd : 1 ≤ u.drift := by
        by_contra! hh
        have hm := mul_nonpos_of_nonneg_of_nonpos hk (by omega : u.drift ≤ 0)
        omega
      have hm := mul_le_mul_of_nonneg_left hd hkl
      have hx : ¬ z < t.position n := fun hh => hpos (hsn.mpr hh)
      rw [mul_one] at hm
      omega
  · intro r s k hr hs hk hmark hcollision
    let i := u.preperiod+r
    let z := t.position i
    have hi : i ≤ 4 := by dsimp [i]; omega
    have hfree (j : ℕ) (hlo : i < j) (hhi : j ≤ i+u.period) : t.position j≠z := by
      by_cases hj : j < 9
      · exact (hsafe i j hlo hj hmark).symm
      · have hh : j=i+5 := by omega
        rw [hh]
        intro he
        have hp := step_parity t i 5
        change t.position (i+5)=t.position i at he
        rw [he,sub_self] at hp
        norm_num at hp
    have he := shift_position u (a := i) (by dsimp [i]; omega) 1
    rw [one_mul,Nat.cast_one,one_mul] at he
    change t.position (i+u.period)=t.position i+u.drift at he
    have hend : t.position (i+u.period)≠z := hfree _ (by omega) (by rfl)
    have hd : u.drift≠0 := by
      intro hn
      apply hend
      simp [z,he,hn]
    have hsign : (z < t.position (i+u.period) ↔ 0 < u.drift) := by
      change t.position i < t.position (i+u.period) ↔ 0 < u.drift
      rw [he]
      omega
    have test (j l : ℕ) (hlo : i < j) (hhi : j ≤ i+u.period) :
        z≠t.position j+(l:ℤ)*u.drift := by
      have hs := keeps_side t z hhi (fun n hn hn' => hfree n (by omega) hn')
      exact side_excludes_shift l (hfree j hlo hhi) hd (hs.trans hsign)
    by_cases hrs : r < s
    · apply test (u.preperiod+s) k (by dsimp [i]; omega) (by dsimp [i]; omega)
      exact hcollision
    · have hk1 : 0 < k := hk.resolve_right hrs
      have hmove : t.position (u.preperiod+u.period+s)=
          t.position (u.preperiod+s)+u.drift := by
        simpa using u.position_at 1 s hs
      apply test (u.preperiod+u.period+s) (k-1) (by dsimp [i]; omega) (by dsimp [i]; omega)
      rw [hmove,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
      change z=t.position (u.preperiod+s)+(k:ℤ)*u.drift at hcollision
      rw [hcollision]
      ring

end BlankPrefix

#print axioms BlankPrefix.no_halt_of_nine_blank_positions
