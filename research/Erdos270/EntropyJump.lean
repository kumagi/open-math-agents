import JumpBound
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A uniform entropy estimate for jumps of the monotone factorial series. -/
namespace Erdos270Jumps
open Filter Finset Chebyshev

private def mass (n m k : ℕ) : ℕ := m^k * n^(n+m-k) * (n+m).choose k

private lemma mass_step {n m k : ℕ} (hk : k<n+m) :
    mass n m (k+1) * ((k+1)*n) = mass n m k * ((n+m-k)*m) := by
  have h := Nat.choose_succ_right_eq (n+m) k
  have he : n+m-k = (n+m-(k+1))+1 := by omega
  unfold mass
  rw [he, pow_succ n, pow_succ m]
  calc
    _ = ((n+m).choose (k+1) * (k+1)) * (m^k*n^(n+m-(k+1))*m*n) := by ring
    _ = _ := by rw [h, ← he]; ring

private lemma mass_max {n m k : ℕ} (hn : 0<n) (hk : k≤n+m) :
    mass n m k ≤ mass n m m := by
  by_cases hkm : k≤ m
  · have step (i : ℕ) (hi : i < m) : mass n m i ≤ mass n m (i+1) := by
      have he := mass_step (n:=n) (m:=m) (k:=i) (by omega)
      have hfac : (i+1)*n ≤ (n+m-i)*m :=
        (Nat.mul_le_mul_right n hi).trans (by
          rw [Nat.mul_comm m n]
          exact Nat.mul_le_mul_right m (by omega))
      exact Nat.le_of_mul_le_mul_right (by rw [he]; exact Nat.mul_le_mul_left _ hfac) (by positivity)
    have aux (j : ℕ) (hj : k≤j) (hjm : j≤ m) : mass n m k ≤ mass n m j := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j _ ih => exact (ih (by omega)).trans (step j (by omega))
    exact aux m hkm le_rfl
  · have hmk : m≤k := by omega
    clear hkm
    induction k, hmk using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      have he := mass_step (n:=n) (m:=m) (k:=k) (by omega)
      have hfac : (n+m-k)*m ≤ (k+1)*n :=
        (Nat.mul_le_mul_right m (show n+m-k≤n by omega)).trans (by
          rw [Nat.mul_comm n m]
          exact Nat.mul_le_mul_right n (by omega))
      have hs : mass n m (k+1) ≤ mass n m k :=
        Nat.le_of_mul_le_mul_right (by rw [he]; exact Nat.mul_le_mul_left _ hfac) (by positivity)
      exact hs.trans (ih (by omega))

/-- A single binomial term at its mode is at least the mean of all the terms. -/
theorem entropy_binomial {n m : ℕ} (hn : 0<n) :
    (n+m)^(n+m) ≤ (n+m+1)*(m^m*n^n*(n+m).choose m) := by
  calc
    _ = ∑ k ∈ range (n+m+1), mass n m k := by
      conv_lhs => rw [Nat.add_comm n m]; arg 2; rw [Nat.add_comm m n]
      exact add_pow m n (n+m)
    _ ≤ ∑ _k ∈ range (n+m+1), mass n m m :=
      sum_le_sum (fun k hk => mass_max hn (by simpa using mem_range.mp hk))
    _ = _ := by simp [mass]

/-- The logarithmic entropy bound holds uniformly for all positive indices. -/
theorem entropy_le_log_choose {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ((n+m:ℕ):ℝ)*Real.log ((n+m:ℕ):ℝ) - (m:ℝ)*Real.log m - (n:ℝ)*Real.log n ≤
      Real.log ((n+m+1:ℕ):ℝ) + Real.log ((n+m).choose m) := by
  have hc : 0 < (n+m).choose m := Nat.choose_pos (by omega)
  have hi : (((n+m:ℕ):ℝ))^(n+m) ≤
      ((n+m+1:ℕ):ℝ) * ((m:ℝ)^m*(n:ℝ)^n*((n+m).choose m:ℝ)) := by
    exact_mod_cast entropy_binomial (m:=m) hn
  have h := Real.log_le_log (by positivity) hi
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h
  linarith

/-- Retaining binomial entropy gives a restriction on every large jump
without an upper bound on the order function. -/
theorem eventual_entropy_jump {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n in atTop,
      ((f (n+1)-f n:ℕ):ℝ)*Real.log n +
      (((n+f n:ℕ):ℝ)*Real.log ((n+f n:ℕ):ℝ)-(f n:ℝ)*Real.log (f n)-(n:ℝ)*Real.log n)
      ≤ psi ((n+f n:ℕ):ℝ) + Real.log ((n+f n+1:ℕ):ℝ) + Real.log n := by
  filter_upwards [eventual_log_jump_bound hf ht hr, eventually_ge_atTop 1,
    tendsto_atTop.mp ht 1] with n h hn hm
  have he := entropy_le_log_choose (m:=f n) hn hm
  let g := f (n+1)-f n
  have h1 : Real.log n ≤ Real.log ((n+f n+2:ℕ):ℝ) := Real.log_le_log
    (by exact_mod_cast hn) (by exact_mod_cast (by omega : n≤n+f n+2))
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (g-1) (α:=ℝ))
  have h3 : (g:ℝ) ≤ (g-1:ℕ)+1 := by exact_mod_cast (show g ≤ g-1+1 by omega)
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.log_natCast_nonneg n)
  change (g:ℝ)*Real.log n + _ ≤ _
  change Real.log ((n+f n).choose (f n)) + ((g-1:ℕ):ℝ)*Real.log ((n+f n+2:ℕ):ℝ) ≤ _ at h
  linarith

/-- PNT jump coefficient at the current relative order x=f(n)/n. -/
noncomputable def jumpCost (x : ℝ) : ℝ :=
  1+x - ((1+x)*Real.log (1+x)-x*Real.log x)

private lemma entropy_ratio {n m : ℝ} (hn : 0<n) (hm : 0 < m) :
    (n+m)*Real.log (n+m)-m*Real.log m-n*Real.log n =
      n*((1+m/n)*Real.log (1+m/n)-(m/n)*Real.log (m/n)) := by
  have he : 1+m/n = (n+m)/n := by field_simp
  rw [he,Real.log_div (by positivity) hn.ne',Real.log_div hm.ne' hn.ne']
  field_simp
  ring

private lemma tiny_log {e : ℝ} (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ e*(n:ℝ) := by
  have hh := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound he
  filter_upwards [hh] with n h
  simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg n),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using h

/-- Uniform rate along the full sequence. No convergence of f(n)/n is assumed. -/
theorem eventual_jump_cost_of_pnt {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f))
    (pnt : ∀ δ : ℝ, 0<δ → ∀ᶠ x : ℝ in atTop, psi x ≤ (1+δ)*x)
    (e : ℝ) (he : 0<e) :
    ∀ᶠ n in atTop, ((f (n+1)-f n:ℕ):ℝ)*Real.log n ≤
        (jumpCost ((f n:ℝ)/n) + e)*n := by
  have hn' : Tendsto (fun n : ℕ => ((n+f n:ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by exact_mod_cast Nat.le_add_right n (f n))
      tendsto_natCast_atTop_atTop
  have hn'' : Tendsto (fun n : ℕ => n+f n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have hsmall := tiny_log (e:=e/6) (by positivity)
  filter_upwards [eventual_entropy_jump hf ht hr,hu,hn'.eventually (pnt (e/6) (by positivity)),
    hsmall,hn''.eventually hsmall,eventually_ge_atTop 1,tendsto_atTop.mp ht 1] with n hj hm hp h1 h2 hn hf1
  change psi ((n+f n:ℕ):ℝ) ≤ _ at hp
  change Real.log ((n+f n+1:ℕ):ℝ) ≤ _ at h2
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hmR : (0:ℝ) < f n := by exact_mod_cast hf1
  have hmn : (f n:ℝ) ≤ n := by exact_mod_cast hm
  have hrn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hmn he.le
  have hmul' := mul_le_mul_of_nonneg_left hrn he.le
  push_cast at hj hp h2
  rw [entropy_ratio hnR hmR] at hj
  have hc : (f n:ℝ)/n*n = f n := div_mul_cancel₀ _ hnR.ne'
  unfold jumpCost
  nlinarith only [hj,hp,h1,h2,hmul,hmul',hc]

theorem jumpCost_continuous : Continuous jumpCost := by
  unfold jumpCost
  fun_prop

/-- Along a subsequence with a limiting relative order, the cost can be
evaluated at the limit, including the endpoint zero. -/
theorem jump_cost_on_subsequence {f a : ℕ → ℕ} {x : ℝ}
    (hf : Monotone f) (ht : Tendsto f atTop atTop) (hu : ∀ᶠ n in atTop, f n ≤ n)
    (hr : ¬ Irrational (Erdos270.series f))
    (pnt : ∀ δ : ℝ, 0<δ → ∀ᶠ t : ℝ in atTop, psi t ≤ (1+δ)*t)
    (ha : Tendsto a atTop atTop) (hx : Tendsto (fun k => (f (a k):ℝ)/a k) atTop (nhds x))
    (e : ℝ) (he : 0<e) :
    ∀ᶠ k in atTop, ((f (a k+1)-f (a k):ℕ):ℝ)*Real.log (a k) ≤
      (jumpCost x+e)*(a k) := by
  have hr' := ha.eventually (eventual_jump_cost_of_pnt hf ht hu hr pnt (e/2) (by positivity))
  have ht' := (jumpCost_continuous.tendsto x).comp hx
  have hsmall := ht'.eventually_lt_const (show jumpCost x < jumpCost x+e/2 by linarith)
  filter_upwards [hr',hsmall] with k h h'
  change jumpCost ((f (a k):ℝ)/a k) < jumpCost x+e/2 at h'
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg (a k)))

#print axioms jump_cost_on_subsequence
#print axioms eventual_jump_cost_of_pnt
#print axioms entropy_binomial
#print axioms eventual_entropy_jump
end Erdos270Jumps
