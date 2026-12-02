import SparseExample
import Mathlib.NumberTheory.Chebyshev

/-! Arithmetic data and the value at one of the hypergeometric E-function
used in the worked sparse example. -/
namespace Erdos270Binary
open Finset Plateau270 Erdos270Modular Chebyshev Nat

def baseCoeff (k : ℕ) : ℚ :=
  (5*k+4:ℕ)*(factorial (2*k):ℚ)/(factorial (3*k+3):ℚ)

def binDen (k : ℕ) :=
  choose (3*k) k * (3*k+1) * (3*k+2) * (3*k+3)

theorem normalized_coeff (k : ℕ) :
    (factorial k:ℚ)*baseCoeff k = (5*k+4:ℕ)/(binDen k:ℚ) := by
  have hc := choose_mul_factorial_mul_factorial (show k≤3*k by omega)
  rw [show 3*k-k=2*k by omega] at hc
  have h := congrArg (fun x : ℕ => (x:ℚ)) hc
  push_cast at h
  unfold baseCoeff binDen
  rw [factorial_succ (3*k+2),factorial_succ (3*k+1),factorial_succ (3*k)]
  push_cast
  have hbc : (0:ℚ)<choose (3*k) k := by exact_mod_cast choose_pos (by omega : k≤3*k)
  field_simp
  rw [← h]
  ring

theorem common_den {k N : ℕ} (hk : k≤N) :
    binDen k ∣ (lcmUpto (3*N+3))^4 := by
  let L := lcmUpto (3*N+3)
  have hn {i : ℕ} (h : 1 ≤ i) (h' : i≤3*N+3) : i∣L := by
    exact Finset.dvd_lcm (f:=id) (s:=Icc 1 (3*N+3)) (mem_Icc.mpr ⟨h,h'⟩)
  have hl : lcmUpto (3*k)∣L := by
    apply Finset.lcm_dvd
    intro i hi
    change i ∣ L
    exact hn (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hc := (choose_dvd_lcmUpto (by omega : k≤3*k)).trans hl
  change _ ∣ L^4
  rw [show L^4=L*L*L*L by ring]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hc (hn (by omega) (by omega)))
    (hn (by omega) (by omega))) (hn (by omega) (by omega))

theorem common_den_log_bound (N : ℕ) :
    Real.log (((lcmUpto (3*N+3))^4:ℕ):ℝ) ≤ 4*(Real.log 4+4)*(3*N+3) := by
  rw [Nat.cast_pow,Real.log_pow,← Chebyshev.psi_eq_log_lcmUpto]
  have h := psi_le_const_mul_self (x:=((3*N+3:ℕ):ℝ)) (by positivity)
  push_cast at h ⊢
  linarith

private noncomputable def baseTerm (j : ℕ) : ℝ :=
  (factorial j:ℝ)/(factorial (j+order (fun _ => false) j):ℝ)

private lemma baseTerm_succ (i : ℕ) : baseTerm (i+1)=term i (order (fun _ => false) (i+1)) := by
  let m := order (fun _ => false) (i+1)
  change (factorial (i+1):ℝ)/(factorial (i+1+m):ℝ)=(P i m:ℝ)⁻¹
  rw [← factorial_mul_ascFactorial (i+1) m, Nat.cast_mul]
  have h : (factorial (i+1):ℝ) ≠ 0 := by exact_mod_cast (factorial_ne_zero _)
  unfold P
  field_simp

private lemma pair_coeff (k : ℕ) : baseTerm (2*k)+baseTerm (2*k+1)=(baseCoeff k:ℝ) := by
  unfold baseTerm baseCoeff
  rw [order_even,order_odd]
  simp only [Bool.false_eq_true,↓reduceIte,add_zero]
  rw [show 2*k+(k+2)=3*k+2 by omega,show 2*k+1+(k+2)=3*k+3 by omega,
    factorial_succ (2*k),factorial_succ (3*k+2)]
  push_cast
  field_simp
  ring

theorem base_value : Erdos270.series (order (fun _ => false)) =
    (∑' k : ℕ, (baseCoeff k:ℝ)) - 1/2 := by
  have hs := (tail_bounds (order (fun _ => false)) (order_monotone _) (n:=0) (by decide)).1
  have hf : Summable baseTerm := (summable_nat_add_iff 1).mp (by simpa only [baseTerm_succ] using hs)
  have he : Summable fun k => baseTerm (2*k) := hf.comp_injective (by intro a b h; change 2*a=2*b at h; omega)
  have ho : Summable fun k => baseTerm (2*k+1) := hf.comp_injective (by intro a b h; change 2*a+1=2*b+1 at h; omega)
  have hpair := tsum_even_add_odd he ho
  rw [← he.tsum_add ho] at hpair
  simp_rw [pair_coeff] at hpair
  rw [hf.tsum_eq_zero_add] at hpair
  simp_rw [baseTerm_succ] at hpair
  rw [← series_eq] at hpair
  have h0 : baseTerm 0=1/2 := by norm_num [baseTerm,order,factorial]
  linarith

theorem coefficient_recurrence (k : ℕ) :
    ((5*k+4)*(3*k+4)*(3*k+5)*(3*k+6):ℕ)*baseCoeff (k+1) =
    ((5*k+9)*(2*k+1)*(2*k+2):ℕ)*baseCoeff k := by
  unfold baseCoeff
  rw [show 2*(k+1)=2*k+2 by omega,show 3*(k+1)+3=3*k+6 by omega,
    factorial_succ (2*k+1),factorial_succ (2*k),factorial_succ (3*k+5),
    factorial_succ (3*k+4),factorial_succ (3*k+3)]
  push_cast
  field_simp
  ring

/-- Any additive group containing the base and excluding Liouville numbers
also excludes the explicit sparse value. -/
theorem sparse_outside {G : AddSubgroup ℝ}
    (hbase : Erdos270.series (order (fun _ => false)) ∈ G)
    (hgroup : ∀ x ∈ G, ¬ Liouville x) :
    Erdos270.series (order (sparse (fun _ => true))) ∉ G :=
  fun hs => hgroup _ (G.sub_mem hbase hs) explicit_liouville

#print axioms coefficient_recurrence
#print axioms sparse_outside
#print axioms base_value
#print axioms normalized_coeff
#print axioms common_den
#print axioms common_den_log_bound
end Erdos270Binary
