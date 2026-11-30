import Mathlib

/-! A one-sided error bound for evaluating repeated monic polynomial division. -/

namespace Erdos270Division

open Polynomial Finset

def NonnegativeCoefficients (p : ℤ[X]) : Prop :=
  ∀ i, 0 ≤ p.coeff i

theorem coeff_mul_nonneg {p q : ℤ[X]} (hp : NonnegativeCoefficients p)
    (hq : NonnegativeCoefficients q) : NonnegativeCoefficients (p*q) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact sum_nonneg fun i _ => mul_nonneg (hp i.1) (hq i.2)

theorem coeff_X_add_nonneg {r : ℤ} (hr : 0 ≤ r) :
    NonnegativeCoefficients (X+C r) := by
  intro n
  rw [coeff_add,coeff_X,coeff_C]
  exact add_nonneg (by split <;> norm_num) (by split <;> simp_all)

private theorem eval_nonneg {p : ℤ[X]} (hp : NonnegativeCoefficients p)
    {r : ℤ} (hr : 0 ≤ r) : 0 ≤ p.eval r := by
  rw [eval_eq_sum, Polynomial.sum_def]
  exact sum_nonneg fun n _ => mul_nonneg (hp n) (pow_nonneg hr n)

private theorem eval_mono {p : ℤ[X]} (hp : NonnegativeCoefficients p)
    {r s : ℤ} (hr : 0 ≤ r) (hrs : r ≤ s) : p.eval r ≤ p.eval s := by
  simp only [eval_eq_sum, Polynomial.sum_def]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs n) (hp n)

private theorem quotient_nonneg {p : ℤ[X]} (hp : NonnegativeCoefficients p)
    {r : ℤ} (hr : 0 ≤ r) : NonnegativeCoefficients (p /ₘ (X-C r)) := by
  intro n
  rw [Polynomial.coeff_divByMonic_X_sub_C]
  exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg hr _) (hp i)

private theorem division_eval (p : ℤ[X]) (r x : ℤ) :
    p.eval x = (x-r)*(p /ₘ (X-C r)).eval x+p.eval r := by
  have h := congrArg (Polynomial.eval x) (p.modByMonic_add_div (X-C r))
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, eval_add,eval_mul,eval_sub,eval_X,
    eval_C,eval_C] at h
  linarith

def linearFactors (roots : List ℤ) (y : ℤ) : ℝ :=
  (roots.map fun r : ℤ => (y : ℝ)-(r : ℝ)).prod

private theorem linearFactors_ge_one {roots : List ℤ} {y : ℤ}
    (h : ∀ r ∈ roots, 1 ≤ (y:ℝ)-(r:ℝ)) : 1 ≤ linearFactors roots y := by
  change 1 ≤ (roots.map fun r : ℤ => (y:ℝ)-(r:ℝ)).prod
  apply List.one_le_prod
  intro a ha
  obtain ⟨r,hr,he⟩ := List.mem_map.mp ha
  rw [← he]
  exact h r hr

/-- The error after subtracting an integer polynomial value is nonnegative and
at most the number of linear divisors times the budget over their common lower bound. -/
theorem at_integer (p : ℤ[X]) (hp : NonnegativeCoefficients p)
    (roots : List ℤ) (B y budget : ℤ) (hB : 0 ≤ B) (hb : p.eval B ≤ budget)
    (D : ℝ) (hD : 1 ≤ D)
    (hr : ∀ d ∈ roots, 0 ≤ d ∧ 1 ≤ B-d ∧ D ≤ (y : ℝ)-(d:ℝ)) :
    ∃ z : ℤ, 0 ≤ ((p.eval y : ℤ) : ℝ)/linearFactors roots y-z ∧
      ((p.eval y : ℤ) : ℝ)/linearFactors roots y-z ≤ (roots.length : ℝ)*budget/D := by
  induction roots generalizing p with
  | nil =>
    refine ⟨p.eval y, ?_⟩
    simp [linearFactors]
  | cons r roots ih =>
    have ⟨hr0,hrB,hrD⟩ := hr r (by simp)
    have hrest (d : ℤ) (hd : d ∈ roots) := hr d (by simp [hd])
    let q := p /ₘ (X-C r)
    have hq : NonnegativeCoefficients q := quotient_nonneg hp hr0
    have hqB : q.eval B ≤ budget := by
      have h1 := le_mul_of_one_le_left (eval_nonneg hq hB) hrB
      have he := division_eval p r B
      change _ = _ * q.eval B + _ at he
      linarith [eval_nonneg hp hr0]
    obtain ⟨z,hzlo,hzhi⟩ := ih q hq hqB hrest
    have hprod := linearFactors_ge_one (roots := roots) (y := y) (fun d hd => hD.trans (hrest d hd).2.2)
    have hpos : 0 < linearFactors roots y := lt_of_lt_of_le zero_lt_one hprod
    have hy : 0 < (y:ℝ)-r := lt_of_lt_of_le zero_lt_one (hD.trans hrD)
    have hfull : D ≤ ((y:ℝ)-r)*linearFactors roots y :=
      hrD.trans (le_mul_of_one_le_right hy.le hprod)
    have hrestTerm : 0 ≤ ((p.eval r : ℤ) : ℝ) / (((y:ℝ)-r)*linearFactors roots y) :=
      div_nonneg (by exact_mod_cast eval_nonneg hp hr0) (mul_nonneg hy.le hpos.le)
    have hrestTerm' : ((p.eval r : ℤ) : ℝ) / (((y:ℝ)-r)*linearFactors roots y) ≤ budget / D := by
      have hbudget : ((p.eval r : ℤ) : ℝ) ≤ budget := by
        exact_mod_cast (eval_mono hp hr0 (by omega : r≤B)).trans hb
      exact (div_le_div_of_nonneg_left (by exact_mod_cast eval_nonneg hp hr0)
        (lt_of_lt_of_le zero_lt_one hD) hfull).trans
        (div_le_div_of_nonneg_right hbudget (by positivity))
    have hdiv : ((p.eval y : ℤ) : ℝ)/linearFactors (r::roots) y =
        ((q.eval y : ℤ) : ℝ)/linearFactors roots y +
          ((p.eval r : ℤ) : ℝ)/(((y:ℝ)-r)*linearFactors roots y) := by
      have he : ((p.eval y : ℤ) : ℝ) = ((y:ℝ)-r)*((q.eval y : ℤ) : ℝ)+((p.eval r : ℤ) : ℝ) := by
        exact_mod_cast division_eval p r y
      rw [he,show linearFactors (r::roots) y=((y:ℝ)-r)*linearFactors roots y by rfl]
      field_simp [hy.ne',hpos.ne']
    refine ⟨z, ?_, ?_⟩
    · linarith
    · rw [hdiv,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,add_div,one_mul]
      linarith

end Erdos270Division

#print axioms Erdos270Division.at_integer
