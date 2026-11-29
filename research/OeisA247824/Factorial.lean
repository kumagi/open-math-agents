import Mathlib

/-!
# The classical Chebyshev factorial combination

This is an elementary tool for bounding the backward rank iterations in
OeisA247824.conjecture_2.R2.H3.
-/

noncomputable section

open Finset MeasureTheory
open scoped BigOperators ArithmeticFunction.vonMangoldt Chebyshev

namespace PrimeCountingBounds

/-- The periodic coefficient of the factorial combination. -/
def kernel (m : ℕ) : ℤ :=
  (m : ℤ) + ((m / 30 : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ) -
    ((m / 3 : ℕ) : ℤ) - ((m / 5 : ℕ) : ℤ)

theorem kernel_mod (m : ℕ) : kernel m = kernel (m % 30) := by
  unfold kernel
  omega

theorem kernel_bounds (m : ℕ) : 0 ≤ kernel m ∧ kernel m ≤ 1 := by
  rw [kernel_mod]
  generalize hm : m % 30 = r
  have hr : r < 30 := hm ▸ Nat.mod_lt m (by decide)
  interval_cases r <;> decide

theorem kernel_eq_one {m : ℕ} (hm : 0 < m) (hm' : m < 6) : kernel m = 1 := by
  interval_cases m <;> decide

/-- A finite log-factorial sum, in the same indexing convention as ψ. -/
def logFact (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, Real.log (d : ℝ)

theorem logFact_eq_sum (n : ℕ) :
    logFact n = ∑ d ∈ Ioc 0 n, (Λ d) * (n / d : ℕ) := by
  have inner (m : ℕ) (hm : m ∈ Ioc 0 n) :
      Real.log (m : ℝ) = ∑ d ∈ (Ioc 0 n).filter (fun d => d ∣ m), Λ d := by
    rw [← ArithmeticFunction.vonMangoldt_sum]
    congr 1
    ext d
    rw [Nat.mem_divisors, mem_filter, mem_Ioc]
    have hm' := mem_Ioc.mp hm
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm'.1, (Nat.le_of_dvd hm'.1 hd).trans hm'.2⟩, hd⟩
    · exact fun h => ⟨h.2, hm'.1.ne'⟩
  calc
    logFact n = ∑ m ∈ Ioc 0 n, ∑ d ∈ (Ioc 0 n).filter (fun d => d ∣ m), Λ d :=
      sum_congr rfl inner
    _ = ∑ d ∈ Ioc 0 n, ∑ m ∈ (Ioc 0 n).filter (fun m => d ∣ m), Λ d := by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun d _ => ?_
      rw [sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

theorem logFact_div_eq_sum (n k : ℕ) :
    logFact (n / k) = ∑ d ∈ Ioc 0 n, (Λ d) * ((n / d) / k : ℕ) := by
  rw [logFact_eq_sum]
  have hf (d : ℕ) : n / k / d = n / d / k := by
    simp_rw [Nat.div_div_eq_div_mul]
    rw [mul_comm]
  simp_rw [hf]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self n k)) fun d hd hdn => ?_
  have hd' := mem_Ioc.mp hd
  have hl : n / k < d := by
    apply lt_of_not_ge
    exact fun h => hdn (mem_Ioc.mpr ⟨hd'.1, h⟩)
  rw [← hf, Nat.div_eq_of_lt hl, Nat.cast_zero, mul_zero]

/-- The Chebyshev logarithmic factorial ratio. -/
def factorialCombination (n : ℕ) : ℝ :=
  logFact n + logFact (n / 30) - logFact (n / 2) - logFact (n / 3) - logFact (n / 5)

theorem factorialCombination_eq_sum (n : ℕ) :
    factorialCombination n = ∑ d ∈ Ioc 0 n, (Λ d) * (kernel (n / d) : ℝ) := by
  unfold factorialCombination
  rw [logFact_eq_sum, logFact_div_eq_sum, logFact_div_eq_sum, logFact_div_eq_sum,
    logFact_div_eq_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [kernel, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  ring

/-- The factorial combination lies between a multiplicative interval
of ψ and the full value of ψ. -/
theorem factorialCombination_bounds (n : ℕ) :
    ψ n - ψ ((n / 6 : ℕ) : ℝ) ≤ factorialCombination n ∧ factorialCombination n ≤ ψ n := by
  rw [factorialCombination_eq_sum]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  constructor
  · have hsub : Ioc 0 (n / 6) ⊆ Ioc 0 n := Ioc_subset_Ioc_right (Nat.div_le_self _ _)
    have he := Finset.sum_sdiff hsub (f := fun d => Λ d)
    rw [← he, add_sub_cancel_right]
    calc
      _ ≤ ∑ d ∈ Ioc 0 n \ Ioc 0 (n / 6), (Λ d) * (kernel (n / d) : ℝ) := by
        refine sum_le_sum fun d hmem => ?_
        obtain ⟨hd, hdn⟩ := mem_sdiff.mp hmem
        have hd' := mem_Ioc.mp hd
        have hcut : n / 6 < d := lt_of_not_ge fun h => hdn (mem_Ioc.mpr ⟨hd'.1, h⟩)
        have hk₁ : 0 < n / d := Nat.div_pos hd'.2 hd'.1
        have hk₂ : n / d < 6 := (Nat.div_lt_iff_lt_mul hd'.1).mpr (by
          simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp hcut)
        rw [kernel_eq_one hk₁ hk₂, Int.cast_one, mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun d _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by exact_mod_cast (kernel_bounds _).1)
  · refine sum_le_sum fun d _ => ?_
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (by exact_mod_cast (kernel_bounds (n / d)).2 :
        (kernel (n / d) : ℝ) ≤ 1) ArithmeticFunction.vonMangoldt_nonneg

private def approx (x : ℝ) : ℝ := x * Real.log x - x + 1

private theorem approx_diff_bounds {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b-a) * Real.log a ≤ approx b - approx a ∧
      approx b - approx a ≤ (b-a) * Real.log b := by
  have hf : IntervalIntegrable Real.log volume a b := intervalIntegral.intervalIntegrable_log'
  have he : approx b - approx a = ∫ x in a..b, Real.log x := by
    rw [integral_log, approx, approx]
    ring
  rw [he]
  constructor
  · have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf
      (fun x hx => Real.log_le_log (by linarith : 0 < a) hx.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  · have h := intervalIntegral.integral_mono_on hab hf intervalIntegrable_const
      (fun x hx => Real.log_le_log (by linarith [hx.1] : 0 < x) hx.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

private theorem logFact_bounds (n : ℕ) (hn : 1 ≤ n) :
    approx n ≤ logFact n ∧ logFact n ≤ approx n + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [approx, logFact, show Ioc 0 1 = {1} by decide]
    have h1 : 1 ≤ n := by omega
    have h1R : (1 : ℝ) ≤ n := by exact_mod_cast h1
    obtain ⟨hl, hu⟩ := ih h1
    have hs : logFact (n+1) = logFact n + Real.log ((n+1 : ℕ) : ℝ) := by
      unfold logFact
      rw [sum_Ioc_succ_top (by omega : 0 ≤ n)]
    rw [hs]
    push_cast
    obtain ⟨h₁, h₂⟩ := approx_diff_bounds h1R (by linarith : (n : ℝ) ≤ n+1)
    have hb : (n : ℝ) + 1 - n = 1 := by ring
    rw [hb, one_mul] at h₁ h₂
    constructor <;> linarith

private theorem logFact_floor_bounds {x : ℝ} (hx : 1 ≤ x) :
    |logFact ⌊x⌋₊ - approx x| ≤ Real.log x := by
  let a := ⌊x⌋₊
  have ha : 1 ≤ a := by
    exact (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by simpa using hx)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hax : (a : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  obtain ⟨h₁, h₂⟩ := logFact_bounds a ha
  obtain ⟨hdl, hdu⟩ := approx_diff_bounds haR hax
  have hgap : x - a ≤ 1 := by
    have h := Nat.lt_floor_add_one x
    change x < (a : ℝ) + 1 at h
    linarith
  have hlog : Real.log (a : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hax
  have hn : 0 ≤ (x - a) * Real.log a := mul_nonneg (sub_nonneg.mpr hax) (Real.log_nonneg haR)
  have hu := mul_le_of_le_one_left (Real.log_nonneg hx) hgap
  change |logFact a - approx x| ≤ Real.log x
  rw [abs_le]
  constructor <;> linarith

/-- The constant in the linear term of Chebyshev's factorial combination. -/
def chebConstant : ℝ := Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

theorem factorialCombination_error {n : ℕ} (hn : 30 ≤ n) :
    |factorialCombination n - (chebConstant * n - 1)| ≤ 5 * Real.log n := by
  have hnR : (30 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h (q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) :
      |logFact (n / q) - approx ((n : ℝ) / q)| ≤ Real.log n := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hd : 1 ≤ (n : ℝ) / q := (le_div_iff₀ (by linarith)).mpr (by
      simpa only [one_mul] using (by exact_mod_cast hqn : (q : ℝ) ≤ n))
    have he := logFact_floor_bounds hd
    rw [Nat.floor_div_eq_div] at he
    exact he.trans (Real.log_le_log (by linarith) (div_le_self h0.le hqR))
  have h1 : |logFact n - approx n| ≤ Real.log n := by
    simpa using h 1 (by decide) (by omega)
  have hg : approx n + approx ((n : ℝ)/30) - approx ((n : ℝ)/2) -
      approx ((n : ℝ)/3) - approx ((n : ℝ)/5) = chebConstant * n - 1 := by
    simp only [approx, chebConstant, Real.log_div h0.ne' (by norm_num : (30 : ℝ) ≠ 0),
      Real.log_div h0.ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div h0.ne' (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div h0.ne' (by norm_num : (5 : ℝ) ≠ 0)]
    ring
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h30l, h30u⟩ := abs_le.mp (h 30 (by decide) hn)
  obtain ⟨h2l, h2u⟩ := abs_le.mp (h 2 (by decide) (by omega))
  obtain ⟨h3l, h3u⟩ := abs_le.mp (h 3 (by decide) (by omega))
  obtain ⟨h5l, h5u⟩ := abs_le.mp (h 5 (by decide) (by omega))
  rw [abs_le]
  unfold factorialCombination
  constructor <;> linarith

theorem factorialCombination_le {n : ℕ} (hn : 30 ≤ n) :
    factorialCombination n ≤ chebConstant * n + 5 * Real.log n := by
  have h := (abs_le.mp (factorialCombination_error hn)).2
  linarith

private theorem chebConstant_log :
    Real.log ((2:ℝ)^15 * 3^10 * 5^6 / 30) = 30 * chebConstant := by
  rw [Real.log_div (by positivity) (by norm_num)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, chebConstant]
  ring

theorem chebConstant_le : chebConstant ≤ (4/3 : ℝ) * Real.log 2 := by
  have h := Real.log_le_log
    (by positivity : 0 < (2:ℝ)^15 * 3^10 * 5^6 / 30)
    (by norm_num : (2:ℝ)^15 * 3^10 * 5^6 / 30 ≤ 2^40)
  rw [chebConstant_log, Real.log_pow] at h
  norm_num at h
  linarith

theorem chebConstant_ge : (13/10 : ℝ) * Real.log 2 ≤ chebConstant := by
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^39)
    (by norm_num : (2:ℝ)^39 ≤ (2:ℝ)^15 * 3^10 * 5^6 / 30)
  rw [chebConstant_log, Real.log_pow] at h
  norm_num at h
  linarith

private theorem log_le_size_mul_log_two (n : ℕ) (hn : 0 < n) :
    Real.log (n : ℝ) ≤ (n.size : ℝ) * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast (Nat.lt_size_self n).le)

private theorem size_div_decreases (n : ℕ) (hn : 0 < n) :
    (n / 6).size + 1 ≤ n.size := by
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  have ht := Nat.lt_size_self n
  rw [show n.size = n.size - 1 + 1 by omega, pow_succ] at ht
  have hu : n / 6 < 2 ^ (n.size - 1) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr
    (ht.trans_le (by gcongr; decide))
  have hg := Nat.size_le.mpr hu
  omega

private theorem primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  have h : n.primesLE ⊆ Ioc 0 n := fun p hp =>
    mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  simpa [Nat.primesLE_card_eq_primeCounting] using card_le_card h

/-- An elementary global bound with linear coefficient (8/5)log 2. -/
theorem psi_le_binary_bound (n : ℕ) :
    ψ n ≤ (8/5 * (n : ℝ) + (150 + 5 * (n.size : ℝ)^2)) * Real.log 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hn : n < 30
    · by_cases hz : n = 0
      · subst n
        simpa [Chebyshev.psi_zero] using (by positivity : 0 ≤ (150 : ℝ) * Real.log 2)
      have hn0 : 0 < n := Nat.pos_of_ne_zero hz
      have h30 : (n : ℝ) ≤ 30 := by exact_mod_cast hn.le
      have hlog : Real.log (n : ℝ) ≤ 5 * Real.log 2 := by
        have h := Real.log_le_log (by exact_mod_cast hn0 : (0 : ℝ) < n)
          (show (n : ℝ) ≤ 2^5 by norm_num; linarith)
        simpa only [Real.log_pow, Nat.cast_ofNat] using h
      have hp := Chebyshev.psi_le_primeCounting_mul_log n
      have hcount : (Nat.primeCounting n : ℝ) ≤ n := by exact_mod_cast primeCounting_le_self n
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      calc
        _ ≤ (n : ℝ) * Real.log n := hp.trans (mul_le_mul_of_nonneg_right hcount hlog0)
        _ ≤ 30 * (5 * Real.log 2) := mul_le_mul h30 hlog hlog0 (by norm_num)
        _ ≤ _ := by
          rw [show (30 : ℝ) * (5 * Real.log 2) = 150 * Real.log 2 by ring]
          apply mul_le_mul_of_nonneg_right _ hl.le
          have hn' : (0 : ℝ) ≤ 8/5 * (n : ℝ) + 5 * (n.size : ℝ)^2 := by positivity
          linarith
    · have hn0 : 0 < n := by omega
      have hn6 : n / 6 < n := Nat.div_lt_self hn0 (by decide)
      have hprev := ih (n / 6) hn6
      have hcut : ((n / 6 : ℕ) : ℝ) * 6 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 6
      have hnR : (0 : ℝ) ≤ n := by positivity
      have hc := mul_le_mul_of_nonneg_right chebConstant_le hnR
      have hbound := (factorialCombination_bounds n).1
      have hcomb := factorialCombination_le (not_lt.mp hn)
      have hlog := log_le_size_mul_log_two n hn0
      have hsize : ((n / 6).size : ℝ) + 1 ≤ n.size := by
        exact_mod_cast size_div_decreases n hn0
      have hsa : (0 : ℝ) ≤ (n / 6).size := by positivity
      have hsb : (0 : ℝ) ≤ n.size := by positivity
      have hsquare : ((n / 6).size : ℝ)^2 + n.size ≤ (n.size : ℝ)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (n.size : ℝ) - (n / 6).size - 1 by linarith) hsb,
          mul_nonneg (show 0 ≤ (n.size : ℝ) - (n / 6).size by linarith) hsa]
      calc
        _ ≤ ((8/5 * ((n/6 : ℕ) : ℝ) + 4/3 * (n : ℝ)) +
            (150 + 5 * (((n/6).size : ℝ)^2 + n.size))) * Real.log 2 := by
          linarith
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hl.le
          linarith

/-- The integer numerator in the binary-length upper bound. -/
def budget (n : ℕ) : ℕ := 8*n + 750 + 25*n.size^2

/-- Bound the number of primes above a power-of-two cutoff using the
Chebyshev bound with a smaller linear coefficient. -/
theorem count_above_binary_cutoff (n k : ℕ) :
    5*k*(Nat.primeCounting n - Nat.primeCounting (2^k)) ≤ budget n := by
  by_cases h : 2^k ≤ n
  · let S := n.primesLE \ (2^k).primesLE
    have hsub : (2^k).primesLE ⊆ n.primesLE := Nat.primesLE_mono h
    have hcard : S.card = Nat.primeCounting n - Nat.primeCounting (2^k) := by
      dsimp [S]
      rw [card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_card_eq_primeCounting]
    have hp : (k : ℝ) * (S.card : ℝ) * Real.log 2 ≤ θ n := by
      calc
        _ = ∑ _p ∈ S, (k : ℝ) * Real.log 2 := by simp [nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hpK : 2^k ≤ p := by
            by_contra! hc
            exact (mem_sdiff.mp hp).2
              (Nat.mem_primesLE.mpr ⟨hc.le, Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1⟩)
          rw [← Real.log_pow]
          apply Real.log_le_log (by positivity)
          exact_mod_cast hpK
        _ ≤ θ n := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          exact sum_le_sum_of_subset_of_nonneg
            (fun p hp => (mem_sdiff.mp hp).1)
            (fun p hp _ => Real.log_natCast_nonneg p)
    rw [hcard] at hp
    have ht := hp.trans ((Chebyshev.theta_le_psi (n : ℝ)).trans (psi_le_binary_bound n))
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc := le_of_mul_le_mul_right ht hlog
    have he : (5:ℝ) * k * ((Nat.primeCounting n - Nat.primeCounting (2^k) : ℕ) : ℝ)
        ≤ 8*(n:ℝ)+750+25*(n.size:ℝ)^2 := by linarith
    unfold budget
    exact_mod_cast he
  · rw [Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting (Nat.le_of_not_ge h)), mul_zero]
    exact Nat.zero_le _

theorem primeCounting_le_cutoff (n k : ℕ) (hk : 0 < k) :
    Nat.primeCounting n ≤ Nat.primeCounting (2^k) + budget n / (5*k) := by
  have h := count_above_binary_cutoff n k
  rw [mul_comm] at h
  have hd := (Nat.le_div_iff_mul_le (by positivity : 0 < 5*k)).mpr h
  omega

private def upperAt (n k : ℕ) : ℕ :=
  let j := max 1 (k-7)
  2^j + budget (2^k) / (5*j) + budget n / (5*k)

private theorem upperAt_sound (n k : ℕ) (hk : 0 < k) :
    Nat.primeCounting n ≤ upperAt n k := by
  have h := primeCounting_le_cutoff n k hk
  let j := max 1 (k-7)
  have hj : 0 < j := zero_lt_one.trans_le (le_max_left _ _)
  have hp := (primeCounting_le_cutoff (2^k) j hj).trans <|
    Nat.add_le_add_right (primeCounting_le_self (2^j)) _
  exact h.trans (Nat.add_le_add_right hp _)

/-- Minimize the bound over the available binary cutoffs. -/
def upper (n : ℕ) : ℕ :=
  (List.range (max 1 n.size)).foldl (fun acc k => min acc (upperAt n (k+1))) n

theorem upper_sound (n : ℕ) : Nat.primeCounting n ≤ upper n := by
  have h (xs : List ℕ) (b : ℕ) (hb : Nat.primeCounting n ≤ b) :
      Nat.primeCounting n ≤ xs.foldl (fun acc k => min acc (upperAt n (k+1))) b := by
    induction xs generalizing b with
    | nil => exact hb
    | cons k xs ih =>
      rw [List.foldl_cons]
      exact ih _ (le_min hb (upperAt_sound n (k+1) (Nat.succ_pos k)))
  exact h _ _ (primeCounting_le_self n)

def backward (k b : ℕ) : ℕ :=
  min b (Nat.primeCounting (k*(b+1322164)-20868473))

private def backwardStepUpper (k b cut : ℕ) : ℕ :=
  min b (upperAt (k*(b+1322164)-20868473) (cut+1))

private theorem backward_schedule_sound (k : ℕ) (cuts : List ℕ)
    (a b : ℕ) (hab : a ≤ b) :
    (backward k)^[cuts.length] a ≤ cuts.foldl (backwardStepUpper k) b := by
  induction cuts generalizing a b with
  | nil => simpa only [List.length_nil, Function.iterate_zero, id_eq, List.foldl_nil] using hab
  | cons cut cuts ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.foldl_cons]
    apply ih
    have ha : k*(a+1322164)-20868473 ≤ k*(b+1322164)-20868473 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab _)) _
    exact min_le_min hab ((Nat.monotone_primeCounting ha).trans
      (upperAt_sound _ _ (Nat.succ_pos cut)))

/-- An elementary lower bound using the binary length of a sixteenth power
to approximate the logarithm in the denominator. -/
def lower (n : ℕ) : ℕ :=
  if n < 30 then 0 else 16 * (13*n - 50*n.size - 20) / (10 * (n^16).size)

theorem lower_sound (n : ℕ) : lower n ≤ Nat.primeCounting n := by
  unfold lower
  by_cases hn : n < 30
  · simp [hn]
  rw [if_neg hn]
  have hn0 : 0 < n := by omega
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : (1 : ℝ) ≤ 2*Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have hC := mul_le_mul_of_nonneg_right chebConstant_ge (by positivity : 0 ≤ (n : ℝ))
  have hF := (abs_le.mp (factorialCombination_error (not_lt.mp hn))).1
  have hΨ := (factorialCombination_bounds n).2
  have hlog := log_le_size_mul_log_two n hn0
  have h16 := log_le_size_mul_log_two (n^16) (pow_pos hn0 _)
  rw [Nat.cast_pow, Real.log_pow] at h16
  norm_num at h16
  have hCountLog := mul_le_mul_of_nonneg_left h16
    (by positivity : 0 ≤ (Nat.primeCounting n : ℝ))
  have hPsiCount := Chebyshev.psi_le_primeCounting_mul_log n
  have hm : (16 * 13 * (n : ℝ) - 16 * (50 * (n.size : ℝ) + 20)) * Real.log 2 ≤
      (10 * (Nat.primeCounting n : ℝ) * ((n^16).size : ℝ)) * Real.log 2 := by
    linarith
  have hl : 16 * 13 * (n : ℝ) ≤
      10 * (Nat.primeCounting n : ℝ) * ((n^16).size : ℝ) +
        16 * (50 * (n.size : ℝ) + 20) := by
    linarith [le_of_mul_le_mul_right hm hL]
  have hi : 16 * 13 * n ≤ 10 * Nat.primeCounting n * (n^16).size + 16 * (50*n.size+20) := by
    exact_mod_cast hl
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_sub, Nat.mul_sub]
  have hr : 10 * (n^16).size * Nat.primeCounting n =
      10 * Nat.primeCounting n * (n^16).size := by ring
  rw [hr]
  omega

def forward (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k*(a+1322164)-20868473) + 1))

def forwardLower (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (lower (k*(a+1322164)-20868473-1) + 1))

theorem forward_iterates_ge (k j start : ℕ) :
    (forwardLower k)^[j] start ≤ (forward k)^[j] start := by
  induction j with
  | zero => simp only [Function.iterate_zero, id_eq, le_refl]
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let x := (forwardLower k)^[j] start
    let y := (forward k)^[j] start
    have hxy : x ≤ y := ih
    have ha : k*(x+1322164)-20868473 ≤ k*(y+1322164)-20868473 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hxy _)) _
    have hb := lower_sound (k*(x+1322164)-20868473-1)
    rw [Nat.primeCounting_sub_one] at hb
    have hc := hb.trans (Nat.monotone_primeCounting' ha)
    exact max_le_max hxy (min_le_min_left _ (Nat.add_le_add_right hc 1))

-- Each block is an upper-cutoff index minus one and its number of repetitions.
private def backwardSchedules : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
   (15, 80795189, [(38,2), (37,2), (36,1), (35,2), (34,2), (33,3), (32,2), (31,3), (30,4), (29,4), (28,5), (27,7), (26,12), (25,51)]),
   (16, 241306528, [(38,2), (37,2), (36,2), (35,3), (34,2), (33,3), (32,4), (31,4), (30,5), (29,6), (28,10), (27,22), (26,35)]),
   (17, 725549660, [(39,1), (38,2), (37,2), (36,3), (35,3), (34,3), (33,4), (32,5), (31,6), (30,9), (29,15), (28,47)]),
   (18, 2245557816, [(39,1), (38,2), (37,3), (36,4), (35,4), (34,4), (33,6), (32,8), (31,12), (30,35), (29,21)]),
   (19, 6571346531, [(39,1), (38,3), (37,4), (36,5), (35,5), (34,7), (33,11), (32,21), (31,43)]),
   (20, 20213716496, [(39,1), (38,5), (37,5), (36,7), (35,9), (34,16), (33,57)]),
   (21, 59851412739, [(39,2), (38,7), (37,8), (36,13), (35,28), (34,42)]),
   (22, 178093075088, [(39,4), (38,11), (37,19), (36,66)]),
   (23, 539000823795, [(39,8), (38,43), (37,49)]),
   (24, 1550885059566, [(39,100)])
  ]

private def scheduleCuts (blocks : List (ℕ × ℕ)) : List ℕ :=
  blocks.flatMap (fun block => List.replicate block.2 block.1)

/-- Upper bounds after 100 backward steps for the indicated R2 slopes. -/
def backwardCaps : List (ℕ × ℕ) :=
  backwardSchedules.map (fun row => (row.1, row.2.1))

/-- Lower bounds after 100 forward steps for the indicated R2 slopes. -/
def forwardCaps : List (ℕ × ℕ) :=
  [(16,268497), (17,1001505), (18,2054310), (19,3714554), (20,6732363),
   (21,12455655), (22,24041865), (23,49656543), (24,106902189), (25,239565950),
   (26,543056888), (27,1247408986), (28,2862635865), (29,6583810510),
   (30,15103757788), (31,34525478894)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem backwardCaps_sound (k b : ℕ) (h : (k,b) ∈ backwardCaps) :
    (backward k)^[100] 1748116320731 ≤ b := by
  have hc : backwardSchedules.all (fun row => decide
      ((scheduleCuts row.2.2).length = 100 ∧
        (scheduleCuts row.2.2).foldl (backwardStepUpper row.1) 1748116320731 ≤ row.2.1)) =
      true := by decide +kernel
  obtain ⟨⟨s, cap, blocks⟩, hs, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩
  obtain ⟨hl, hcap⟩ := of_decide_eq_true (List.all_eq_true.mp hc _ hs)
  have hb := backward_schedule_sound s (scheduleCuts blocks) 1748116320731 1748116320731 le_rfl
  rw [hl] at hb
  exact hb.trans hcap

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem forwardCaps_sound (k a : ℕ) (h : (k,a) ∈ forwardCaps) :
    a ≤ (forward k)^[100] 1 := by
  have hc : forwardCaps.all (fun x => decide (x.2 ≤ (forwardLower x.1)^[100] 1)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hc _ h)).trans (forward_iterates_ge k 100 1)

end PrimeCountingBounds

#print axioms PrimeCountingBounds.logFact_eq_sum
#print axioms PrimeCountingBounds.factorialCombination_bounds
#print axioms PrimeCountingBounds.factorialCombination_le
#print axioms PrimeCountingBounds.psi_le_binary_bound
#print axioms PrimeCountingBounds.count_above_binary_cutoff
#print axioms PrimeCountingBounds.lower_sound
#print axioms PrimeCountingBounds.backwardCaps_sound
#print axioms PrimeCountingBounds.forwardCaps_sound
