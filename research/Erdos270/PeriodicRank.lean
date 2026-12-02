import JumpBound

/-! Fourier pivots for periodic half-linear sums and sound local congruence elimination. -/

namespace Erdos270PeriodicRank

theorem middle_pivot (z : ℂ) (hz : ‖z‖=1) : 1-3/(2*z) ≠ 0 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  intro h
  have he : 2*z=3 := by
    field_simp [hn] at h
    linear_combination h
  have he' := congrArg norm he
  rw [norm_mul, hz] at he'
  norm_num at he'

theorem local_rank (z a b c : ℂ) (hz : ‖z‖=1)
    (hj : b*(1-3/(2*z))+c*(2/3)=0)
    (ht : a*3+b*(2-9/(2*z))=0)
    (hb : c*(-1/3)=0) : a=0 ∧ b=0 ∧ c=0 := by
  have hc : c=0 := (mul_eq_zero.mp hb).resolve_right (by norm_num)
  subst c
  simp only [zero_mul,add_zero] at hj
  have hh := (mul_eq_zero.mp hj).resolve_right (middle_pivot z hz)
  subst b
  simp only [zero_mul,add_zero] at ht
  exact ⟨(mul_eq_zero.mp ht).resolve_right (by norm_num),rfl,rfl⟩

/-- Every letter of a zero-row sequence must have support at every lag.
The lags are integers, allowing either sign and covering wrapped sequences. -/
theorem support_at_lag {A G : Type*} [AddCommGroup G] (s : Finset ℤ)
    (w : ℤ → A) (v : ℤ → A → G) (active : Set A)
    (ha : ∀ n, w n ∈ active)
    (rows : ∀ n, ∑ i ∈ s, v i (w (n-i)) = 0)
    (n h : ℤ) (hh : h ∈ s) :
    ∃ choice : ℤ → A, (∀ i, choice i ∈ active) ∧
      ∑ i ∈ s.erase h, v i (choice i) = -v h (w n) := by
  refine ⟨fun i => w (n+h-i), fun i => ha _, ?_⟩
  have hrow := rows (n+h)
  rw [← Finset.add_sum_erase _ _ hh] at hrow
  rw [add_sub_cancel_right] at hrow
  exact eq_neg_of_add_eq_zero_right hrow

#print axioms middle_pivot
#print axioms local_rank
#print axioms support_at_lag
end Erdos270PeriodicRank
