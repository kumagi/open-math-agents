import Recurrent
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Central

/-! A jump-size obstruction from the least common multiple of prefix denominators. -/
namespace Erdos270Jumps
open Finset Filter Plateau270 Chebyshev Nat

def prefixDen (n m : ℕ) := m.factorial*lcmUpto (n+m)

private lemma lcm_mono_dvd {i j : ℕ} (h : i≤j) : lcmUpto i ∣ lcmUpto j := by
  unfold lcmUpto
  apply Finset.lcm_dvd
  intro k hk
  exact dvd_lcm (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans h⟩)

theorem prefix_dvd (f : ℕ → ℕ) (hf : Monotone f) {n i : ℕ} (hi : i<n) :
    P i (f (i+1)) ∣ prefixDen n (f n) := by
  have hl := hf (show i+1≤n by omega)
  unfold P prefixDen
  rw [Nat.ascFactorial_eq_factorial_mul_choose (i+1)]
  apply Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hl)
  exact (choose_dvd_lcmUpto (by omega)).trans (lcm_mono_dvd (by omega))

/-- A rational monotone series forces the telescoping tail denominator at the
next jump to fit inside a common denominator that depends only on n and f(n). -/
theorem eventual_tail_den_bound {f : ℕ → ℕ} (hf : Monotone f)
    (ht : Tendsto f atTop atTop) (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n in atTop, (f (n+1)-1)*P n (f (n+1)-1) ≤ prefixDen n (f n) := by
  obtain ⟨q,hq⟩ := not_not.mp hr
  let t := fun i => term i (f (i+1))
  have hqt : (q:ℝ) = ∑' i,t i := hq.trans (by
    unfold Erdos270.series t term
    simp only [Erdos270Records.P_eq_prod, Nat.cast_prod])
  have hp (i : ℕ) : 0<t i := inv_pos.mpr (by exact_mod_cast ppos i (f (i+1)))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tendsto_atTop.mp ht 2)
  have hs : Summable t := by
    apply (summable_nat_add_iff K).mp
    apply (constant_tail K 0).summable.of_nonneg_of_le (fun i => (hp _).le)
    intro i
    exact (anti (i+K)).antitone (hK _ (by omega))
  filter_upwards [eventually_ge_atTop (max K q.den)] with n hn
  let D := prefixDen n (f n)
  have hden : q.den ∣ D := by
    apply dvd_trans _ (dvd_mul_left _ _)
    change q.den ∣ (Icc 1 (n+f n)).lcm id
    apply dvd_lcm (b:=q.den)
    exact mem_Icc.mpr ⟨q.den_pos,by omega⟩
  have hD : 0<D := Nat.mul_pos (Nat.factorial_pos _) (lcmUpto_pos _)
  obtain ⟨u,hu⟩ := hden
  obtain ⟨z,hz⟩ : ∑ i ∈ range n, (D:ℝ)*t i ∈ (Int.castRingHom ℝ).range :=
    sum_mem fun i hi => ⟨(D/P i (f (i+1)):ℕ), by
      rw [eq_intCast,Int.cast_natCast,Nat.cast_div (prefix_dvd f hf (mem_range.mp hi))
        (by exact_mod_cast (ppos _ _).ne')]
      rfl⟩
  rw [eq_intCast] at hz
  have heq := (hs.mul_left (D:ℝ)).sum_add_tsum_nat_add n
  simp only [tsum_mul_left] at heq
  rw [← hqt,← hz] at heq
  have hqr := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
  push_cast at hqr
  have hv : (D:ℝ) = q.den*u := by exact_mod_cast hu
  have hInt : (D:ℝ)*(∑' i,t (i+n)) = ((u*q.num-z:ℤ):ℝ) := by
    push_cast
    linear_combination heq + (q:ℝ)*hv + (u:ℝ)*hqr
  have hpos := ((summable_nat_add_iff n).mpr hs).tsum_pos (fun i => (hp _).le) 0 (hp _)
  have hpz := mul_pos (by exact_mod_cast hD : 0<(D:ℝ)) hpos
  rw [hInt] at hpz
  have hone : 1 ≤ u*q.num-z := by have := Int.cast_pos.mp hpz; omega
  let k := f (n+1)-2
  have hg : f (n+1)=k+2 := by have := hK (n+1) (by omega); dsimp [k]; omega
  have htail : (∑' i,t (i+n)) ≤ tail n k := by
    rw [← (constant_tail n k).tsum_eq]
    apply ((summable_nat_add_iff n).mpr hs).tsum_le_tsum _ (constant_tail n k).summable
    intro i
    apply (anti (i+n)).antitone
    rw [← hg]
    exact hf (by omega)
  have hlow : 1 ≤ (D:ℝ)*(∑' i,t (i+n)) := by rw [hInt]; exact_mod_cast hone
  have hall := hlow.trans (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg D))
  unfold tail at hall
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast dpos n k : (0:ℝ) < den n k), one_mul] at hall
  have hdle : den n k ≤ D := by exact_mod_cast hall
  rw [hg,show k+2-1=k+1 by omega]
  exact hdle

theorem jump_product {n m r : ℕ} (ht : (r-1)*P n (r-1) ≤ prefixDen n m) :
    (n+m).choose m * (n+m+2)^(r-m-1) ≤ lcmUpto (n+m) := by
  by_cases hj : m+1 < r
  · let g := r-m-1
    have he : r-1=m+g := by dsimp [g]; omega
    have hpow := Nat.pow_succ_le_ascFactorial (n+2+m) g
    have hsplit : P n m * (n+2+m).ascFactorial g = P n (r-1) := by
      rw [he]
      exact Nat.ascFactorial_mul_ascFactorial (n+2) m g
    have hbase : m.factorial*(n+m).choose m ≤ P n m := by
      unfold P
      rw [Nat.ascFactorial_eq_factorial_mul_choose (n+1)]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    apply (Nat.mul_le_mul_left_iff (Nat.factorial_pos m)).mp
    calc
      _ = (m.factorial*(n+m).choose m) * (n+2+m)^g := by dsimp [g]; rw [show n+2+m=n+m+2 by omega]; ring
      _ ≤ P n m * (n+2+m).ascFactorial g := Nat.mul_le_mul hbase hpow
      _ = P n (r-1) := hsplit
      _ ≤ (r-1)*P n (r-1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := ht
  · rw [show r-m-1=0 by omega,pow_zero,mul_one]
    exact Nat.le_of_dvd (lcmUpto_pos _) (choose_dvd_lcmUpto (by omega))

/-- Exact jump inequality in logarithmic form, with no asymptotic constants. -/
theorem eventual_log_jump_bound {f : ℕ → ℕ} (hf : Monotone f)
    (ht : Tendsto f atTop atTop) (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n in atTop, Real.log ((n+f n).choose (f n)) +
       ((f (n+1)-f n-1:ℕ):ℝ) * Real.log ((n+f n+2:ℕ):ℝ) ≤ psi ((n+f n:ℕ):ℝ) := by
  filter_upwards [eventual_tail_den_bound hf ht hr] with n h
  have hn := jump_product h
  have hchoose := Nat.choose_pos (show f n ≤ n+f n by omega)
  have he : (0:ℝ) < ((n+f n).choose (f n):ℝ) := by exact_mod_cast hchoose
  have hh := Real.log_le_log (show (0:ℝ)<((n+f n).choose (f n):ℝ)*((n+f n+2:ℕ):ℝ)^(f (n+1)-f n-1) by positivity)
    (show _ ≤ (lcmUpto (n+f n):ℝ) by exact_mod_cast hn)
  rw [Real.log_mul he.ne' (by positivity),Real.log_pow,← psi_eq_log_lcmUpto] at hh
  exact hh

private lemma log_choose_lower {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    (m:ℝ)*Real.log 4 ≤ Real.log m + Real.log ((n+m).choose m) := by
  have hc : m.centralBinom ≤ (n+m).choose m := Nat.choose_le_choose m (by omega : 2*m ≤ n+m)
  have he := (Nat.four_pow_lt_mul_centralBinom m hm).le.trans (Nat.mul_le_mul_left m hc)
  have he' : (4:ℝ)^m ≤ (m:ℝ)*((n+m).choose m : ℝ) := by exact_mod_cast he
  have hch : 0 < (n+m).choose m := Nat.choose_pos (by omega)
  have hl := Real.log_le_log (by positivity) he'
  rwa [Real.log_pow,Real.log_mul (by exact_mod_cast (by omega : m ≠ 0))
    (by exact_mod_cast hch.ne')] at hl

/-- Loss of one exponent and the central binomial prefactor together cost at
most twice log n. This version exposes the exact Chebyshev input. -/
theorem eventual_psi_jump {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n in atTop, ((f (n+1)-f n:ℕ):ℝ)*Real.log n ≤
      psi ((n+f n:ℕ):ℝ) - f n*Real.log 4 + 2*Real.log n := by
  filter_upwards [eventual_log_jump_bound hf ht hr,hu,tendsto_atTop.mp ht 4] with n h hfn hbig
  let g := f (n+1)-f n
  have hm := log_choose_lower hbig hfn
  have hmn := Real.log_le_log (by exact_mod_cast (by omega : 0<f n))
    (show (f n:ℝ) ≤ n by exact_mod_cast hfn)
  have h1 : Real.log n ≤ Real.log ((n+f n+2:ℕ):ℝ) := Real.log_le_log
    (by exact_mod_cast (by omega : 0<n)) (by exact_mod_cast (by omega : n≤n+f n+2))
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (g-1) (α:=ℝ))
  have h3 : (g:ℝ) ≤ (g-1:ℕ)+1 := by exact_mod_cast (show g ≤ g-1+1 by omega)
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.log_natCast_nonneg n)
  change (g:ℝ)*Real.log n ≤ _
  change Real.log ((n+f n).choose (f n)) + ((g-1:ℕ):ℝ)*Real.log ((n+f n+2:ℕ):ℝ) ≤ _ at h
  linarith

theorem eventual_elementary_jump {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n in atTop, ((f (n+1)-f n:ℕ):ℝ)*Real.log n ≤
      n*Real.log 4 + 2*Real.sqrt ((n+f n:ℕ):ℝ)*Real.log ((n+f n:ℕ):ℝ) + 2*Real.log n := by
  filter_upwards [eventual_psi_jump hf ht hu hr, eventually_ge_atTop 1] with n h hn
  have hψ := psi_le (show (1:ℝ) ≤ ((n+f n:ℕ):ℝ) by exact_mod_cast (show 1 ≤ n+f n by omega))
  push_cast at *
  linarith

private lemma log_linear {e : ℝ} (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ e*(n:ℝ) := by
  have hh := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound he
  filter_upwards [hh] with n h
  simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg n),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using h

private lemma tendsto_index_order (f : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((n+f n:ℕ):ℝ)) atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by exact_mod_cast Nat.le_add_right n (f n))
    tendsto_natCast_atTop_atTop

/-- Uniform jump rate from the elementary Chebyshev inequality in Mathlib. -/
theorem eventual_jump_log_four {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f))
    (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop,
      ((f (n+1)-f n:ℕ):ℝ)*Real.log n ≤ (Real.log 4 + e)*n := by
  have hsmall := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp_tendsto
    (tendsto_index_order f)).bound (show 0 < e/8 by positivity)
  filter_upwards [eventual_elementary_jump hf ht hu hr,hu,hsmall,log_linear (show 0 < e/4 by positivity)]
    with n h hb hsm hl
  let x : ℝ := ((n+f n:ℕ):ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hlog : Real.log x ≤ (e/8)*Real.sqrt x := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] using hsm
  have h2 : x ≤ 2*(n:ℝ) := by dsimp [x]; exact_mod_cast (by omega : n+f n ≤ 2*n)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
  have h4 := mul_le_mul_of_nonneg_left h2 he.le
  change _ ≤ (n:ℝ)*Real.log 4+2*Real.sqrt x*Real.log x+2*Real.log n at h
  nlinarith only [h,h3,h4,hl,congrArg (fun z : ℝ => e*z) (Real.sq_sqrt hx)]

/-- The standard prime number theorem upper estimate sharpens the leading
constant to one. The analytic input is isolated explicitly. -/
theorem eventual_jump_one_of_pnt {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f))
    (pnt : ∀ δ : ℝ, 0<δ → ∀ᶠ x : ℝ in atTop, psi x ≤ (1+δ)*x)
    (e : ℝ) (he : 0<e) :
    ∀ᶠ n in atTop, ((f (n+1)-f n:ℕ):ℝ)*Real.log n ≤ (1+e)*(n:ℝ) := by
  have h4 : 1 < Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  let δ := min (e/2) (Real.log 4-1)
  have hδ : 0<δ := lt_min (by positivity) (by linarith)
  have hp := (tendsto_index_order f).eventually (pnt δ hδ)
  filter_upwards [eventual_psi_jump hf ht hu hr, hp, log_linear (show 0<e/4 by positivity)] with n h hψ hl
  have hδe : δ ≤ e/2 := min_le_left ..
  have hδ4 : δ ≤ Real.log 4-1 := min_le_right ..
  have ha := mul_le_mul_of_nonneg_right hδe (Nat.cast_nonneg n (α:=ℝ))
  have hb := mul_le_mul_of_nonneg_right hδ4 (Nat.cast_nonneg (f n) (α:=ℝ))
  change psi ((n+f n:ℕ):ℝ) ≤ _ at hψ
  push_cast at h hψ
  nlinarith only [h,hψ,hl,ha,hb]

/-- Retain the contribution of the current order to the asymptotic estimate. -/
theorem eventual_weighted_jump_of_pnt {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f))
    (pnt : ∀ δ : ℝ, 0<δ → ∀ᶠ x : ℝ in atTop, psi x ≤ (1+δ)*x)
    (e : ℝ) (he : 0<e) :
    ∀ᶠ n in atTop, ((f (n+1)-f n:ℕ):ℝ)*Real.log n + (Real.log 4-1)*f n ≤ (1+e)*n := by
  have hp := (tendsto_index_order f).eventually (pnt (e/4) (by positivity))
  filter_upwards [eventual_psi_jump hf ht hu hr, hp, hu, log_linear (show 0<e/4 by positivity)]
    with n h hψ hm hl
  change psi ((n+f n:ℕ):ℝ) ≤ _ at hψ
  have he' := mul_le_mul_of_nonneg_left (show (f n:ℝ) ≤ n by exact_mod_cast hm) he.le
  push_cast at h hψ
  nlinarith only [h,hψ,hl,he']

theorem irrational_of_frequent_large_jumps {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) {e : ℝ} (he : 0<e)
    (hj : ∃ᶠ n : ℕ in atTop, (Real.log 4+e)*(n:ℝ) < ((f (n+1)-f n:ℕ):ℝ)*Real.log n) :
    Irrational (Erdos270.series f) := by
  by_contra hr
  exact hj (by
    filter_upwards [eventual_jump_log_four hf ht hu hr e he] with n hn
    exact not_lt.mpr hn)

#print axioms eventual_weighted_jump_of_pnt
#print axioms irrational_of_frequent_large_jumps
#print axioms eventual_jump_log_four
#print axioms eventual_jump_one_of_pnt
#print axioms eventual_psi_jump
#print axioms eventual_elementary_jump
#print axioms eventual_log_jump_bound
#print axioms eventual_tail_den_bound
end Erdos270Jumps
