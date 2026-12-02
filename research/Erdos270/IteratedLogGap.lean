import NearReturnLog

/-! A second-order necessary growth bound for rational factorial series. -/

namespace Erdos270NearReturns

open Filter
open scoped Topology

/-- A bound with the next iterated logarithm in the denominator. -/
noncomputable def iteratedGap (n : ℕ) : ℝ :=
  let L := Real.log (n:ℝ)
  let U := Real.log L
  L / (U - Real.log U + 50)

private theorem small_window {c : ℕ} {L U : ℝ} (hL : 25 ≤ L) (hU : 2 ≤ U)
    (hu : U = Real.log L) (hc : (c:ℝ) ≤ L/(U-Real.log U+50)) :
    Real.log (nearWindowCost (c+1)) < L - Real.log 2 ∧ (c:ℝ) ≤ L := by
  have lpos : 0 < L := by linarith
  have upos : 0 < U := by linarith
  have logTwo : Real.log (2:ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have logThree : Real.log (3:ℝ) ≤ 2 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3) using 1
    norm_num
  have logFive : Real.log (5:ℝ) ≤ 4 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5) using 1
    norm_num
  have logFour : Real.log (4:ℝ) ≤ 3 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4) using 1
    norm_num
  have hhalf := Real.log_le_sub_one_of_pos (div_pos upos (by norm_num : (0:ℝ)<2))
  rw [Real.log_div upos.ne' (by norm_num)] at hhalf
  have hd : U/2 ≤ U-Real.log U+50 := by linarith
  have hd1 : 1 ≤ U-Real.log U+50 := by linarith
  have hmul := (le_div_iff₀ (by linarith : 0 < U-Real.log U+50)).mp hc
  have cn : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
  have hcL : (c:ℝ) ≤ L := (le_mul_of_one_le_right cn hd1).trans hmul
  refine ⟨?_,hcL⟩
  have huL : U ≤ L := by rw [hu]; linarith [Real.log_le_sub_one_of_pos lpos]
  have hsmall : (c:ℝ)+2 ≤ 4*L/U := by
    apply (le_div_iff₀ upos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd cn]
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(c:ℝ)+2) hsmall
  rw [Real.log_div (by positivity) upos.ne', Real.log_mul (by norm_num) lpos.ne', ← hu] at hlog
  have hcost := window_log_linear c
  have hK : 4+4*Real.log (2:ℝ)+2*Real.log 5+2 ≤ 18 := by linarith
  have hlin := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (c:ℝ)+1)
  by_cases hz : c=0
  · subst c
    norm_num at hcost hlin ⊢
    linarith
  · have hone : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    nlinarith [mul_le_mul_of_nonneg_left hlog cn, mul_le_mul_of_nonneg_left logFour cn]

/-- Repeated near-index returns at the second-order threshold imply irrationality. -/
theorem irrational_of_frequent_iterated_gap (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ n)
    (h : ∃ᶠ n : ℕ in atTop, ((n-f n:ℕ):ℝ) ≤ iteratedGap n) :
    Irrational (Erdos270.series f) := by
  apply irrational_of_near_index_windows f hf hu
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have hslow := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : 0<(1:ℝ)/4)
  apply frequently_atTop.mpr
  intro T
  obtain ⟨n,hn,hc,hL,hU,hs⟩ := frequently_atTop.mp
    (h.and_eventually (((tendsto_atTop.mp ht) 25).and (((tendsto_atTop.mp ht') 2).and hslow))) (2*T+4)
  let c := n-f n
  obtain ⟨hcost,hcl⟩ := small_window (c := c) hL hU rfl hc
  have hlogn : 0 ≤ Real.log (n:ℝ) := by linarith
  have hslow' : Real.log (n:ℝ) ≤ (1/4:ℝ)*(n:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hlogn,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hs
  have hc4 : 4*c ≤ n := by exact_mod_cast (show (4:ℝ)*c ≤ n by linarith)
  let m := n-(c+1)
  have hmn : m+(c+1)=n := by dsimp [m]; omega
  have hm2 : n ≤ m*2 := by dsimp [m]; omega
  refine ⟨m,by dsimp [m]; omega,c+1,by omega,?_,?_⟩
  · rw [hmn]
    dsimp [m,c]
    omega
  · have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    rw [← Real.log_div hn'.ne' (by norm_num)] at hcost
    have hpos : 0 < nearWindowCost (c+1) := by unfold nearWindowCost; positivity
    exact ((Real.log_lt_log_iff hpos (by positivity)).mp hcost).trans_le
      ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast hm2))

theorem eventual_iterated_gap_of_rational (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n : ℕ in atTop, iteratedGap n < ((n-f n:ℕ):ℝ) := by
  have hn : ¬ ∃ᶠ n : ℕ in atTop, ((n-f n:ℕ):ℝ) ≤ iteratedGap n :=
    fun h => hr (irrational_of_frequent_iterated_gap f hf hu h)
  exact (not_frequently.mp hn).mono (fun _ h => lt_of_not_ge h)

/-- Every fixed subtraction in the second logarithm is eventually allowed. -/
theorem eventual_shifted_log_gap (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f)) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (n:ℝ)/(Real.log (Real.log (n:ℝ))-A) < ((n-f n:ℕ):ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have ht'' : Tendsto (fun n : ℕ => Real.log (Real.log (Real.log (n:ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht'
  filter_upwards [eventual_iterated_gap_of_rational f hf hu hr,
    (tendsto_atTop.mp ht) 1, (tendsto_atTop.mp ht') 2,
    (tendsto_atTop.mp ht'') (50+A)] with n h hL hU hA
  apply lt_of_le_of_lt _ h
  unfold iteratedGap
  have hpos : 0 < Real.log (Real.log (n:ℝ)) := by linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

end Erdos270NearReturns

#print axioms Erdos270NearReturns.irrational_of_frequent_iterated_gap
#print axioms Erdos270NearReturns.eventual_iterated_gap_of_rational

#print axioms Erdos270NearReturns.eventual_shifted_log_gap
