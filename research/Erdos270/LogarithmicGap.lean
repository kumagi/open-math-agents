import BoundedGap

/-! Applying the window criterion to logarithmically growing deficits. -/

namespace Erdos270Logarithmic

open Filter Finset
open scoped Topology

noncomputable def cost (C : ℕ) : ℝ :=
  (2:ℝ)^C*((C:ℝ)^2*(5*(C:ℝ)+2)^C+3)

private theorem cost_pos (C : ℕ) : 0 < cost C := by unfold cost; positivity

theorem log_cost (C : ℕ) :
    Real.log (cost C) ≤
      (C:ℝ)*Real.log ((C:ℝ)+2)+(C:ℝ)*(Real.log 2+Real.log 5+2)+Real.log 3 := by
  by_cases hC : C=0
  · simp [hC,cost]
  have hNat : 1≤C := by omega
  have h₁ : (1:ℝ) ≤ C := by exact_mod_cast hNat
  have hp : 0 < (C:ℝ) := by linarith
  have hBase : (1:ℝ) ≤ 5*(C:ℝ)+2 := by linarith
  have hPow : 5*(C:ℝ)+2 ≤ (5*(C:ℝ)+2)^C := by
    simpa using pow_le_pow_right₀ hBase hNat
  have hSquare : (1:ℝ) ≤ (C:ℝ)^2 := one_le_pow₀ h₁
  have hThree : (3:ℝ) ≤ (C:ℝ)^2*(5*(C:ℝ)+2)^C := by
    calc
      3 ≤ 5*(C:ℝ)+2 := by linarith
      _ ≤ (5*(C:ℝ)+2)^C := hPow
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hSquare
  have he :
      cost C ≤ (2:ℝ)^C*(2*(C:ℝ)^2*(5*(C:ℝ)+2)^C) := by
    unfold cost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hlog := Real.log_le_log (cost_pos C) he
  have hprod :
      Real.log ((2:ℝ)^C*(2*(C:ℝ)^2*(5*(C:ℝ)+2)^C)) =
        (C:ℝ)*Real.log 2+Real.log 2+2*Real.log (C:ℝ)+(C:ℝ)*Real.log (5*(C:ℝ)+2) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
    ring
  rw [hprod] at hlog
  have hsmall : Real.log (C:ℝ) ≤ (C:ℝ) := (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  have hfive : Real.log (5*(C:ℝ)+2) ≤ Real.log 5+Real.log ((C:ℝ)+2) := by
    calc
      _ ≤ Real.log (5*((C:ℝ)+2)) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul (by norm_num) (by positivity)
  have h53 : Real.log (2:ℝ) ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hfive hp.le]

private theorem log_cost_scaled {ε : ℝ} (he : 0<ε) :
    ∃ L : ℝ, ∀ C : ℕ,
      Real.log (cost C) ≤ (1+ε)*((C:ℝ)*Real.log ((C:ℝ)+2))+L := by
  let K := Real.log (2:ℝ)+Real.log 5+2
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2), Real.log_pos (by norm_num : (1:ℝ)<5)]
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (K/ε))
  refine ⟨(N:ℝ)*K+Real.log 3, ?_⟩
  intro C
  have hCN : (0:ℝ) ≤ C := by positivity
  have hlog : 0 ≤ Real.log ((C:ℝ)+2) := Real.log_nonneg (by linarith)
  have hAux : (C:ℝ)*K ≤ ε*((C:ℝ)*Real.log ((C:ℝ)+2))+(N:ℝ)*K := by
    by_cases h : N ≤ C
    · have hcast : (N:ℝ) ≤ C := by exact_mod_cast h
      have hlt : Real.exp (K/ε) < (C:ℝ)+2 := by linarith
      have hε := Real.log_lt_log (Real.exp_pos _) hlt
      rw [Real.log_exp] at hε
      have hh : K ≤ ε*Real.log ((C:ℝ)+2) :=
        (div_le_iff₀ he).mp hε.le |>.trans_eq (mul_comm _ _)
      have hmul := mul_le_mul_of_nonneg_left hh hCN
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hK]
    · have hcast : (C:ℝ) ≤ N := by exact_mod_cast (show C≤N by omega)
      have hmul := mul_le_mul_of_nonneg_right hcast hK
      linarith [mul_nonneg he.le (mul_nonneg hCN hlog)]
  have hcost := log_cost C
  change _ ≤ (C:ℝ)*Real.log ((C:ℝ)+2)+(C:ℝ)*K+Real.log 3 at hcost
  nlinarith

private theorem eventually_half (f : ℕ → ℕ) {α : ℝ} (ha : α<1)
    (h : ∀ᶠ k in atTop, f k ≤ k ∧
      ((k-f k:ℕ):ℝ)*Real.log (((k-f k:ℕ):ℝ)+2) ≤ α*Real.log (k:ℝ)) :
    ∀ᶠ k in atTop, f k ≤ k ∧ k ≤ 2*f k := by
  have hp : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlo := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0<Real.log (2:ℝ)/4 by positivity)
  filter_upwards [h,hlo,eventually_ge_atTop (1:ℕ)] with k hk hlog hk1
  refine ⟨hk.1,?_⟩
  have hp1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hlog0 : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg hp1
  have hlog' : Real.log (k:ℝ) ≤ (Real.log (2:ℝ)/4)*(k:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hlog0,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using hlog
  let c := k-f k
  have hc0 : (0:ℝ) ≤ c := by positivity
  have hcl : Real.log (2:ℝ) ≤ Real.log ((c:ℝ)+2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hh : (c:ℝ)*Real.log (2:ℝ) ≤ (Real.log (2:ℝ)/4)*(k:ℝ) :=
    (mul_le_mul_of_nonneg_left hcl hc0).trans
      (hk.2.trans ((mul_le_of_le_one_left hlog0 ha.le).trans hlog'))
  have hh' : (c:ℝ)*Real.log (2:ℝ) ≤ ((k:ℝ)/4)*Real.log (2:ℝ) := hh.trans_eq (by ring)
  have hx : (2:ℝ)*(c:ℝ) ≤ k := by
    linarith [le_of_mul_le_mul_right hh' hp,Nat.cast_nonneg (α := ℝ) k]
  have hq : 2*c ≤ k := by exact_mod_cast hx
  dsimp [c] at hq
  omega

/-- A deficit satisfying c log(c+2) ≤ α log n with α<1 forces irrationality. -/
theorem irrational_of_logarithmic_deficit (f : ℕ → ℕ) (α : ℝ) (hα : 0<α) (hα' : α<1)
    (h : ∀ᶠ k in atTop, f k ≤ k ∧
      ((k-f k:ℕ):ℝ)*Real.log (((k-f k:ℕ):ℝ)+2) ≤ α*Real.log (k:ℝ)) :
    Irrational (Erdos270.series f) := by
  have hhalf := eventually_half f hα' h
  apply Erdos270BoundedGap.irrational_of_recurrent_windows f hhalf
  let ε := (1-α)/(2*α)
  have he : 0<ε := div_pos (sub_pos.mpr hα') (by positivity)
  let β := (1+ε)*α
  have hβ : β=(1+α)/2 := by
    dsimp [β,ε]
    field_simp [hα.ne']
    ring
  have hb : β<1 := by rw [hβ]; linarith
  obtain ⟨L,hL⟩ := log_cost_scaled he
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hhalf.and h)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (L/(1-β)))
  apply frequently_atTop.mpr
  intro k
  let n := k+K+N+1
  have hn : 0<n := by dsimp [n]; omega
  let s := Ioc n (2*n)
  have hs : s.Nonempty := ⟨n+1,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  let C := s.sup fun j => j-f j
  obtain ⟨j,hj,hmax⟩ := exists_mem_eq_sup s hs (fun j => j-f j)
  have hC : C=j-f j := hmax
  have ⟨hjl,hju⟩ := mem_Ioc.mp hj
  have hjk : K≤j := by dsimp [n] at hjl; omega
  have hCn : C≤n := by
    have hh := (hK j hjk).1.2
    rw [hC]
    omega
  refine ⟨n,by dsimp [n]; omega,C,hCn,?_,?_⟩
  · intro i hi hi'
    have hin : i∈s := mem_Ioc.mpr ⟨hi,hi'⟩
    have hh : i-f i ≤ C := le_sup (f := fun j => j-f j) hin
    omega
  · have hcl : (C:ℝ)*Real.log ((C:ℝ)+2) ≤ α*Real.log (2*(n:ℝ)) := by
      rw [hC]
      have hlog : Real.log (j:ℝ) ≤ Real.log (2*(n:ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0<j by omega))
          (by exact_mod_cast hju)
      exact (hK j hjk).2.2.trans (mul_le_mul_of_nonneg_left hlog hα.le)
    have hm : 0 ≤ 1+ε := by linarith
    have hcBound : Real.log (cost C) ≤ β*Real.log (2*(n:ℝ))+L := by
      calc
        _ ≤ (1+ε)*((C:ℝ)*Real.log ((C:ℝ)+2))+L := hL C
        _ ≤ (1+ε)*(α*Real.log (2*(n:ℝ)))+L :=
          add_le_add (mul_le_mul_of_nonneg_left hcl hm) le_rfl
        _ = _ := by unfold β; ring
    have hnc : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by dsimp [n]; omega)
    have hnp : (0:ℝ)<n := by exact_mod_cast hn
    have hexp : Real.exp (L/(1-β)) < 2*(n:ℝ) := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    have hcomp := (div_lt_iff₀ (sub_pos.mpr hb)).mp hlog
    have hlt : Real.log (cost C) < Real.log (2*(n:ℝ)) := by
      exact hcBound.trans_lt (by nlinarith)
    have hcost := (Real.log_lt_log_iff (cost_pos C) (by positivity)).mp hlt
    exact hcost.trans (by linarith)

/-- A quotient of the first two logarithms bounds the local deficit expression. -/
theorem eventual_log_from_quotient (f : ℕ → ℕ) (α : ℝ) (hα' : α < 1) :
    ∀ᶠ k : ℕ in atTop,
      ((k-f k:ℕ):ℝ) ≤ α*Real.log (k:ℝ)/Real.log (Real.log (k:ℝ)) →
      ((k-f k:ℕ):ℝ)*Real.log (((k-f k:ℕ):ℝ)+2) ≤ α*Real.log (k:ℝ) := by
  have ht : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun k : ℕ => Real.log (Real.log (k:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [(tendsto_atTop.mp ht) 4,(tendsto_atTop.mp ht') 2] with k hk1 hk2
  intro hk
  let c : ℝ := ((k-f k:ℕ):ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : (0:ℝ) < Real.log (Real.log (k:ℝ)) := by linarith
  have he : c*Real.log (Real.log (k:ℝ)) ≤ α*Real.log (k:ℝ) :=
    (le_div_iff₀ hp).mp hk
  have hmid : 2*c ≤ Real.log (k:ℝ) := by
    calc
      2*c = c*2 := mul_comm _ _
      _ ≤ c*Real.log (Real.log (k:ℝ)) := mul_le_mul_of_nonneg_left hk2 hc
      _ ≤ α*Real.log (k:ℝ) := he
      _ ≤ Real.log (k:ℝ) := mul_le_of_le_one_left (by linarith) hα'.le
  have hcl : c+2 ≤ Real.log (k:ℝ) := by linarith
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hcl) hc).trans he

/-- In particular, the deficit may grow like any subunit multiple of log n / log log n. -/
theorem irrational_of_log_div_loglog (f : ℕ → ℕ) (α : ℝ) (hα : 0<α) (hα' : α<1)
    (h : ∀ᶠ k in atTop, f k ≤ k ∧
      ((k-f k:ℕ):ℝ) ≤ α*Real.log (k:ℝ)/Real.log (Real.log (k:ℝ))) :
    Irrational (Erdos270.series f) := by
  apply irrational_of_logarithmic_deficit f α hα hα'

  filter_upwards [h,eventual_log_from_quotient f α hα'] with k hk hlog
  exact ⟨hk.1,hlog hk.2⟩

end Erdos270Logarithmic

#print axioms Erdos270Logarithmic.irrational_of_logarithmic_deficit
#print axioms Erdos270Logarithmic.irrational_of_log_div_loglog
