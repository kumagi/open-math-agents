import TernaryCount
import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Data.Nat.Digits.Lemmas

/-! Natural density zero for exponents whose shifted powers of two omit the ternary digit two. -/

namespace A060318

open Filter Finset
open scoped Classical Topology

theorem all_digits_iff (n : ℕ) :
    (∀ i, digit i n ≠ 2) ↔ 2 ∉ Nat.digits 3 (2^n-1) := by
  let L := Nat.digits 3 (2^n-1)
  have hd (i : ℕ) : L.getD i 0 = digit i n :=
    Nat.getD_digits _ _ (by decide)
  constructor
  · intro h hmem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmem
    have he := congrArg (fun a : Option ℕ => a.getD 0) hi
    rw [← List.getD_eq_getElem?_getD, hd] at he
    exact h i he
  · intro h i hi
    have he : L.getD i 0 = 2 := (hd i).trans hi
    cases ho : L[i]? with
    | none => simp [List.getD_eq_getElem?_getD, ho] at he
    | some a =>
      have ha : a = 2 := by simpa [List.getD_eq_getElem?_getD, ho] using he
      subst a
      exact h (List.mem_of_getElem? ho)

private theorem interval_ratio_bound (M N k : ℕ) (hn : 0 < N) :
    (((range N).filter (fun i => good (k+1) (M+i))).card : ℝ) / N ≤
      ((2 : ℝ)/3)^k + (2 : ℝ)^(k+1)/N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2*3^k := by positivity
  have hc : (((range N).filter (fun i => good (k+1) (M+i))).card : ℝ) ≤
      ((↑(N/(2*3^k)) : ℝ)+1)*2^(k+1) := by
    exact_mod_cast uniform_interval_count M N k
  have hdiv : ((↑(N/(2*3^k)) : ℝ)) ≤ (N : ℝ)/(2*3^k) := by
    apply (le_div_iff₀ hP).mpr
    exact_mod_cast Nat.div_mul_le_self N (2*3^k)
  calc
    _ ≤ ((↑(N/(2*3^k)) : ℝ)+1)*2^(k+1)/N := div_le_div_of_nonneg_right hc hN.le
    _ ≤ ((N : ℝ)/(2*3^k)+1)*2^(k+1)/N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (by positivity)) hN.le
    _ = _ := by
      rw [div_pow, pow_succ (2 : ℝ) k]
      field_simp

/-- The densities in intervals of length N tend uniformly in their starting points to zero. -/
theorem missing_two_interval_density_zero (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (((range N).filter (fun i => 2 ∉ Nat.digits 3 (2^(M+i)-1))).card : ℝ) / N < ε := by
  have hp : Tendsto (fun k : ℕ => ((2 : ℝ)/3)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := (hp.eventually (Iio_mem_nhds (show (0 : ℝ) < ε/2 by positivity))).exists
  have hl : ∀ᶠ N : ℕ in atTop, (2 : ℝ)^(k+1)/(ε/2) < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hl, eventually_ge_atTop (1 : ℕ)] with N hlarge hpos
  intro M
  have hN : (0 : ℝ) < N := by exact_mod_cast hpos
  have hpN : (2 : ℝ)^(k+1)/N < ε/2 := by
    apply (div_lt_iff₀ hN).mpr
    have h := (div_lt_iff₀ (show (0 : ℝ)<ε/2 by positivity)).mp hlarge
    simpa [mul_comm] using h
  have hs : (range N).filter (fun i => 2 ∉ Nat.digits 3 (2^(M+i)-1)) ⊆
      (range N).filter (fun i => good (k+1) (M+i)) := by
    intro n hn
    obtain ⟨hr,ha⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hr, fun i _ => (all_digits_iff (M+n)).mpr ha i⟩
  have hcard : (((range N).filter (fun i => 2 ∉ Nat.digits 3 (2^(M+i)-1))).card : ℝ) ≤
      ((range N).filter (fun i => good (k+1) (M+i))).card := by exact_mod_cast card_le_card hs
  have hle := div_le_div_of_nonneg_right hcard hN.le
  change ((2 : ℝ)/3)^k < ε/2 at hk
  linarith only [hle, interval_ratio_bound M N k hpos, hk, hpN]

/-- Exponents with no digit two in the entire shifted ternary expansion have density zero. -/
theorem missing_two_density_zero :
    Set.HasDensity {n : ℕ | 2 ∉ Nat.digits 3 (2^n-1)} 0 := by
  let A : Set ℕ := {n : ℕ | 2 ∉ Nat.digits 3 (2^n-1)}
  have repr (N : ℕ) :
      A.partialDensity Set.univ N = ((range N).filter (· ∈ A)).card / (N : ℝ) := by
    have hs : (↑((range N).filter (· ∈ A)) : Set ℕ) = A ∩ Set.Iio N := by
      ext n
      simp [and_comm]
    have hn : Set.Iio N = (↑(range N) : Set ℕ) := by ext n; simp
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    rw [← hs, Set.ncard_coe_finset, hn, Set.ncard_coe_finset, card_range]
  show Tendsto (fun N => A.partialDensity Set.univ N) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [missing_two_interval_density_zero ε he] with N h
  rw [Real.dist_eq, sub_zero, repr, abs_of_nonneg (by positivity)]
  simpa only [A, Set.mem_ofPred_eq, Nat.zero_add] using h 0

end A060318

#print axioms A060318.all_digits_iff
#print axioms A060318.missing_two_interval_density_zero
#print axioms A060318.missing_two_density_zero
