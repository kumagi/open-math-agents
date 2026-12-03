import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Separate the scalar recentering error into a finite odd-modulus certificate,
a published explicit PNT bound, and an elementary mean bound for inverse totients.
Broadbent, Kadiri, Lumley, Ng and Wilk, Table 15 at 5,000,000, give 0.15952
in place of 4/25. For the totient estimate expand d/φ(d) over squarefree
divisors and bound the resulting odd Euler product by the telescoping product
of (1+1/(2j))/(1+1/(2j+2)), starting at j=1.
-/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- Uniform finite certificate with every odd modulus allowed. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → n ≤ 5000000 → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  |Chebyshev.theta n - (n : ℝ)| *
    (∑ d ∈ (Icc 2 D).filter Odd, |(ArithmeticFunction.moebius d : ℝ)| *
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) ≤ (n : ℝ) / 24

/-- Explicit prime number theorem, rounded outwards from BKLNW Table 15. -/
def H2 : Prop := ∀ n : ℕ, 5000000 < n →
  |Chebyshev.theta n - (n : ℝ)| ≤ (4 / 25 : ℝ) * n / (Real.log n)^2

/-- Odd inverse totients have this elementary uniform logarithmic majorant. -/
def H3 : Prop := ∀ t : ℕ, 1 ≤ t →
  (∑ d ∈ (Icc 1 t).filter Odd, (1 : ℝ) / Nat.totient d) ≤
    (3 / 2 : ℝ) * (1 + Real.log t / 2)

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

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  intro hfinite hpnt htot n hn he
  dsimp only
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let W := fun d : ℕ => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / Nat.totient d
  have htheta : (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    congr 1
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  rw [htheta]
  change |Chebyshev.theta n - (n : ℝ)| * (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n), W d) ≤ _
  have hsub : (Icc 2 D).filter (fun d => d.Coprime n) ⊆ (Icc 2 D).filter Odd := by
    intro d hd
    rcases mem_filter.mp hd with ⟨hd, hc⟩
    exact mem_filter.mpr ⟨hd, (hc.coprime_dvd_right (even_iff_two_dvd.mp he)).odd_of_right⟩
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => weight_nonneg d)) (abs_nonneg _))
  by_cases hb : n ≤ 5000000
  · exact hfinite n hn hb he
  have hbig : 5000000 < n := by omega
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
        mul_le_mul_of_nonneg_left (htot _ hroot) (by positivity)
      _ ≤ (L/2) * ((3/2) * (1 + L/4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change Real.log n.sqrt ≤ L / 2 at hrlog
        linarith
      _ ≤ L^2 / 4 := by nlinarith [mul_nonneg hLpos.le (sub_nonneg.mpr hL)]
  calc
    _ ≤ |Chebyshev.theta n - (n : ℝ)| * (L^2 / 4) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ ((4 / 25 : ℝ) * n / L^2) * (L^2 / 4) := mul_le_mul_of_nonneg_right (hpnt _ hbig) (by positivity)
    _ = (n : ℝ) / 25 := by field_simp [ne_of_gt hLpos] <;> ring
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) n]

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
