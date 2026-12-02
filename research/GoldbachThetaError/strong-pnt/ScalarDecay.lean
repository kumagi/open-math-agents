import ThetaDecay
import OddTotients
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! The scalar error with odd moduli, normalized by n, decays faster than
any fixed inverse power of log n. -/
namespace GoldbachThetaDecay
open Finset Filter

def cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))

noncomputable def oddWeight (n : ℕ) : ℝ :=
  ∑ d ∈ (Icc 2 (cutoff n)).filter Odd,
    |(ArithmeticFunction.moebius d:ℝ)| * Real.log d / Nat.totient d

noncomputable def coprimeWeight (n : ℕ) : ℝ :=
  ∑ d ∈ (Icc 2 (cutoff n)).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d:ℝ)| * Real.log d / Nat.totient d

private lemma log_le_half {d n : ℕ} (hd : 0 < d) (hsq : d ^ 2 ≤ n) :
    Real.log d ≤ Real.log n / 2 := by
  have hs : (d : ℝ)^2 ≤ n := by exact_mod_cast hsq
  have h := Real.log_le_log (by positivity) hs
  rw [Real.log_pow] at h
  norm_num at h
  linarith

private lemma weight_nonneg (d : ℕ) :
    0 ≤ |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / Nat.totient d :=
  div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)


theorem odd_weight_le {n : ℕ} (hbig : 5000000 < n) : oddWeight n ≤ (Real.log n)^2/4 := by
  let D := cutoff n
  let W := fun d : ℕ => |(ArithmeticFunction.moebius d:ℝ)| * Real.log d / Nat.totient d
  let L : ℝ := Real.log n
  have hL : 12 ≤ L := by
    have hh : (2 : ℝ)^18 ≤ n := by exact_mod_cast (show 2^18 ≤ n by omega)
    have hh' := Real.log_le_log (by norm_num) hh
    rw [Real.log_pow] at hh'
    norm_num at hh'
    dsimp [L]
    linarith [Real.log_two_gt_d9]
  have hLpos : 0 < L := by linarith
  have hroot : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hD : D ≤ n.sqrt := Nat.sqrt_le_sqrt (Nat.div_le_self ..)
  have hindex : (Icc 2 D).filter Odd ⊆ (Icc 1 n.sqrt).filter Odd := by
    apply filter_subset_filter
    exact Icc_subset_Icc (by decide) hD
  have hrlog := log_le_half (by omega : 0 < n.sqrt) (Nat.sqrt_le' n)
  have hsum : (∑ d ∈ (Icc 2 D).filter Odd, W d) ≤ L^2 / 4 := by
    calc
      _ ≤ ∑ d ∈ (Icc 2 D).filter Odd, (L/2) * (1 / (Nat.totient d : ℝ)) := by
        apply sum_le_sum
        intro d hd
        have hdi := mem_Icc.mp (mem_filter.mp hd).1
        have hdroot := hdi.2.trans hD
        have hlog : Real.log d ≤ L/2 :=
          log_le_half (by omega) ((Nat.pow_le_pow_left hdroot 2).trans (Nat.sqrt_le' n))
        have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        dsimp [W]
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_right hm (Real.log_natCast_nonneg _)).trans (by simpa using hlog)
      _ = (L/2) * ∑ d ∈ (Icc 2 D).filter Odd, (1 : ℝ) / Nat.totient d := by rw [mul_sum]
      _ ≤ (L/2) * ∑ d ∈ (Icc 1 n.sqrt).filter Odd, (1 : ℝ) / Nat.totient d := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg hindex (by intros; positivity)
      _ ≤ (L/2) * ((3/2) * (1 + Real.log n.sqrt / 2)) :=
        mul_le_mul_of_nonneg_left (GoldbachOddTotients.sum_odd_inverse_totients _ hroot) (by positivity)
      _ ≤ (L/2) * ((3/2) * (1 + L/4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change Real.log n.sqrt ≤ L / 2 at hrlog
        linarith
      _ ≤ L^2 / 4 := by nlinarith [mul_nonneg hLpos.le (sub_nonneg.mpr hL)]
  exact hsum

theorem odd_scalar_decay (k : ℕ) :
    Tendsto (fun n : ℕ => |Chebyshev.theta n-n| * oddWeight n * (Real.log n)^k / n)
      atTop (nhds 0) := by
  have ht := (theta_log_decay (2+k)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    have hw : 0 ≤ oddWeight n := sum_nonneg (fun d _ => weight_nonneg d)
    exact div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hw)
      (pow_nonneg (Real.log_natCast_nonneg _) k)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 5000000] with n hn
    have hw := odd_weight_le hn
    have hlog := pow_nonneg (Real.log_natCast_nonneg n) k
    have hl : oddWeight n ≤ (Real.log n)^2 := by linarith [sq_nonneg (Real.log n)]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (abs_nonneg (Chebyshev.theta n-n))) hlog
    change _ ≤ |Chebyshev.theta n-n| * (Real.log n)^(2+k)/n
    rw [pow_add]
    exact div_le_div_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)

theorem even_coprime_le_odd {n : ℕ} (he : Even n) : coprimeWeight n ≤ oddWeight n := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => weight_nonneg d)
  intro d hd
  rcases mem_filter.mp hd with ⟨h,hc⟩
  exact mem_filter.mpr ⟨h,(hc.coprime_dvd_right (even_iff_two_dvd.mp he)).odd_of_right⟩

theorem eventual_even_scalar (k : ℕ) (e : ℝ) (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |Chebyshev.theta n-n| * coprimeWeight n * (Real.log n)^k < e*n := by
  filter_upwards [(odd_scalar_decay k).eventually_lt_const he,eventually_gt_atTop 0] with n h hn
  intro hEven
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (even_coprime_le_odd hEven)
    (abs_nonneg (Chebyshev.theta n-n))) (pow_nonneg (Real.log_natCast_nonneg n) k)
  exact hx.trans_lt ((div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp h)

#print axioms odd_scalar_decay
#print axioms eventual_even_scalar
end GoldbachThetaDecay
