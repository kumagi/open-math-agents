import NearReturns
import LogarithmicGap

/-! Sparse logarithmic near-index returns suffice for irrationality. -/

namespace Erdos270NearReturns

open Filter
open scoped Topology

private theorem positive_window_cost (J : ℕ) : 0 < nearWindowCost J := by
  unfold nearWindowCost
  positivity

private theorem window_cost_le (J : ℕ) :
    nearWindowCost J ≤ (2:ℝ)^(J+1)*Erdos270Logarithmic.cost J := by
  have hbase : (5*(2*(J:ℝ))+2)^J ≤ (2:ℝ)^J*(5*(J:ℝ)+2)^J := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have htwo : 1 ≤ (2:ℝ)^J := one_le_pow₀ (by norm_num)
  have hfactor : 0 ≤ (J:ℝ)*(2*(J:ℝ)) := by positivity
  have hsix : (1:ℝ) ≤ (2:ℝ)^J*6 := by linarith
  have hcore : 1+(J:ℝ)*(2*J)*(5*(2*(J:ℝ))+2)^J ≤
      (2:ℝ)^J*(2*(J:ℝ)^2*(5*(J:ℝ)+2)^J+6) := by
    calc
      _ ≤ 1+(J:ℝ)*(2*J)*((2:ℝ)^J*(5*(J:ℝ)+2)^J) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase hfactor)
      _ = 1+(2:ℝ)^J*(2*(J:ℝ)^2*(5*(J:ℝ)+2)^J) := by ring
      _ ≤ (2:ℝ)^J*6+(2:ℝ)^J*(2*(J:ℝ)^2*(5*(J:ℝ)+2)^J) :=
        add_le_add hsix le_rfl
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_left hcore (show 0 ≤ (2:ℝ)^J by positivity)
  unfold nearWindowCost Erdos270Logarithmic.cost
  push_cast
  rw [pow_succ]
  exact h.trans_eq (by ring)

private theorem window_log_linear (c : ℕ) :
    Real.log (nearWindowCost (c+1)) ≤
      (c:ℝ)*Real.log ((c:ℝ)+2)+
        ((c:ℝ)+1)*(4+4*Real.log 2+2*Real.log 5+2)+Real.log 3 := by
  have hout := Real.log_le_log (positive_window_cost (c+1)) (window_cost_le (c+1))
  have hp : 0 < Erdos270Logarithmic.cost (c+1) := by
    unfold Erdos270Logarithmic.cost
    positivity
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow] at hout
  have hmain := Erdos270Logarithmic.log_cost (c+1)
  push_cast at hout hmain
  have hb : Real.log ((c:ℝ)+1+2) ≤ Real.log 2+Real.log ((c:ℝ)+2) := by
    calc
      _ ≤ Real.log (2*((c:ℝ)+2)) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul (by norm_num) (by positivity)
  have hprod := mul_le_mul_of_nonneg_left hb (show 0 ≤ (c:ℝ)+1 by positivity)
  have hshort : Real.log ((c:ℝ)+2) ≤ (c:ℝ)+1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have htwo : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hfive : 0 ≤ Real.log (5:ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) htwo,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hfive]

private theorem window_log_absorbed {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, ∀ c : ℕ, Real.log (nearWindowCost (c+1)) ≤
      (1+ε)*((c:ℝ)*Real.log ((c:ℝ)+2))+L := by
  let K := (4:ℝ)+4*Real.log 2+2*Real.log 5+2
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2),Real.log_nonneg (by norm_num : (1:ℝ)≤5)]
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (K/ε))
  refine ⟨((N:ℝ)+1)*K+Real.log 3,?_⟩
  intro c
  have hc := window_log_linear c
  change _ ≤ (c:ℝ)*Real.log ((c:ℝ)+2)+((c:ℝ)+1)*K+Real.log 3 at hc
  have hcl : 0 ≤ (c:ℝ)*Real.log ((c:ℝ)+2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c]))
  by_cases h : c ≤ N
  · have hN' : (c:ℝ) ≤ N := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right (show (c:ℝ)+1 ≤ (N:ℝ)+1 by linarith) hK
    nlinarith [mul_nonneg he.le hcl]
  · have hh : (N:ℝ) ≤ c := by exact_mod_cast (show N ≤ c by omega)
    have hlarge := Real.log_lt_log (Real.exp_pos _)
      (show Real.exp (K/ε) < (c:ℝ)+2 by linarith)
    rw [Real.log_exp] at hlarge
    have hmul : K ≤ ε*Real.log ((c:ℝ)+2) :=
      ((div_le_iff₀ he).mp hlarge.le).trans_eq (mul_comm _ _)
    have hcK := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) c)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hK]

/-- The logarithmic deficit need only be small on an unbounded subsequence. -/
theorem irrational_of_frequent_logarithmic_deficit (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ n) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (h : ∃ᶠ n : ℕ in atTop,
      ((n-f n:ℕ):ℝ)*Real.log (((n-f n:ℕ):ℝ)+2) ≤ α*Real.log (n:ℝ)) :
    Irrational (Erdos270.series f) := by
  apply irrational_of_near_index_windows f hf hu
  let ε := (1-α)/(2*α)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  let β := (1+ε)*α
  have hβ : β < 1 := by
    have heq : β=(α+1)/2 := by
      dsimp [β,ε]
      field_simp [ha.ne']
      ring
    rw [heq]
    linarith
  obtain ⟨L,hL⟩ := window_log_absorbed he
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp ((L+Real.log 2)/(1-β)))
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlittle := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < Real.log (2:ℝ)/4 by positivity)
  have hgood := (h.and_eventually (hu.and hlittle))
  apply frequently_atTop.mpr
  intro T
  obtain ⟨n,hn,hc,hu',hslow⟩ := frequently_atTop.mp hgood (2*T+N+4)
  let c := n-f n
  let J := c+1
  let m := n-J
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  have hslow' : Real.log (n:ℝ) ≤ (Real.log (2:ℝ)/4)*(n:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hlogn,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hslow
  have hc4 : 4*c ≤ n := by
    have hlt := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) c] : (2:ℝ) ≤ (c:ℝ)+2)
    have hh : (c:ℝ)*Real.log 2 ≤ (Real.log 2/4)*(n:ℝ) :=
      (mul_le_mul_of_nonneg_left hlt (by positivity)).trans
        (hc.trans ((mul_le_of_le_one_left hlogn (by linarith)).trans hslow'))
    have hh' : ((4:ℝ)*(c:ℝ))*Real.log 2 ≤ (n:ℝ)*Real.log 2 := by linarith
    exact_mod_cast (le_of_mul_le_mul_right hh' hlog2)
  have hmn : m+J=n := by dsimp [m,J]; omega
  have hhalf : n ≤ 2*m := by dsimp [m,J]; omega
  refine ⟨m,by omega,J,by dsimp [J]; omega,?_,?_⟩
  · rw [hmn]
    dsimp [m,J,c]
    omega
  · have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    have hbig := Real.log_lt_log (Real.exp_pos _)
      (show Real.exp ((L+Real.log 2)/(1-β)) < (n:ℝ) by linarith)
    rw [Real.log_exp] at hbig
    have hthreshold := (div_lt_iff₀ (sub_pos.mpr hβ)).mp hbig
    have hbound : Real.log (nearWindowCost J) ≤ β*Real.log (n:ℝ)+L := by
      dsimp only [J]
      have hcoef : 0 ≤ 1+ε := by linarith
      refine (hL c).trans ?_
      calc
        _ ≤ (1+ε)*(α*Real.log (n:ℝ))+L :=
          add_le_add (mul_le_mul_of_nonneg_left hc hcoef) le_rfl
        _ = _ := by dsimp [β]; ring
    have hh : Real.log (nearWindowCost J) < Real.log ((n:ℝ)/2) := by
      rw [Real.log_div hn'.ne' (by norm_num : (2:ℝ) ≠ 0)]
      exact hbound.trans_lt (by linarith)
    have hcost := (Real.log_lt_log_iff (positive_window_cost J) (by positivity)).mp hh
    exact hcost.trans_le ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by exact_mod_cast (show n ≤ m*2 by omega)))

/-- A deficit bounded by a subunit multiple of log n / log log n on a subsequence suffices. -/
theorem irrational_of_frequent_log_div_loglog (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ n) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (h : ∃ᶠ n : ℕ in atTop,
      ((n-f n:ℕ):ℝ) ≤ α*Real.log (n:ℝ)/Real.log (Real.log (n:ℝ))) :
    Irrational (Erdos270.series f) := by
  apply irrational_of_frequent_logarithmic_deficit f hf hu α ha ha'
  exact (h.and_eventually (Erdos270Logarithmic.eventual_log_from_quotient f α ha')).mono
    (fun _ hn => hn.2 hn.1)

/-- A rational value forces the deficit to exceed every subcritical logarithmic bound eventually. -/
theorem eventual_gap_of_rational (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f))
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ n : ℕ in atTop, α*Real.log (n:ℝ)/Real.log (Real.log (n:ℝ)) < ((n-f n:ℕ):ℝ) := by
  have hn : ¬ ∃ᶠ n : ℕ in atTop,
      ((n-f n:ℕ):ℝ) ≤ α*Real.log (n:ℝ)/Real.log (Real.log (n:ℝ)) :=
    fun h => hr (irrational_of_frequent_log_div_loglog f hf hu α ha ha' h)
  exact (not_frequently.mp hn).mono (fun _ h => lt_of_not_ge h)

end Erdos270NearReturns

#print axioms Erdos270NearReturns.irrational_of_frequent_logarithmic_deficit

#print axioms Erdos270NearReturns.irrational_of_frequent_log_div_loglog
#print axioms Erdos270NearReturns.eventual_gap_of_rational
