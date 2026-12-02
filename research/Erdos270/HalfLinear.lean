import DyadicOrder

/-! Asymptotic slope of the dyadic order on the entire sequence. -/
namespace Erdos270Jumps
open Filter

theorem dyadic_relative_order :
    Tendsto (fun n : ℕ => (dyadicOrder n:ℝ)/n) atTop (nhds (1/2)) := by
  let k := fun n : ℕ => (n-1).log2
  have htop : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2^b+1)] with n hn
    exact (Nat.le_log2 (by have := Nat.two_pow_pos b; omega : n-1≠0)).mpr (by omega)
  have hlow : Tendsto (fun n : ℕ => (1/2:ℝ)-1/n) atTop (nhds (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hhigh : Tendsto (fun n : ℕ => (1/2:ℝ)+1/(k n+1)) atTop (nhds (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp htop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have hval : n ≤ 2*dyadicOrder n+1 := by
      have h : n/2 ≤ dyadicOrder n := le_max_left ..
      omega
    have hv : (n:ℝ) ≤ 2*(dyadicOrder n:ℝ)+1 := by exact_mod_cast hval
    apply (le_div_iff₀ hp).mpr
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have htwo : 2^(k n) ≤ n := (Nat.log2_self_le (by omega : n-1≠0)).trans (by omega)
    have hfloor : ((n/2:ℕ):ℝ) ≤ n/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast Nat.div_mul_le_self n 2
    have hk1 : (0:ℝ)<(k n:ℝ)+1 := by positivity
    have hleft : (((2^(k n))/2:ℕ):ℝ) ≤ n/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (Nat.div_mul_le_self (2^(k n)) 2).trans htwo
    have hright : (((2^(k n))/(k n+1):ℕ):ℝ) ≤ (n:ℝ)/((k n:ℝ)+1) := by
      apply (le_div_iff₀ hk1).mpr
      exact_mod_cast (Nat.div_mul_le_self (2^(k n)) (k n+1)).trans htwo
    have hh : (dyadicOrder n:ℝ) ≤ (n:ℝ)/2 + (n:ℝ)/((k n:ℝ)+1) := by
      change ((max (n/2) (height (k n)):ℕ):ℝ) ≤ _
      rw [Nat.cast_max]
      apply max_le
      · linarith [div_nonneg hp.le hk1.le]
      · unfold height
        push_cast
        linarith
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ _ := hh
      _ = _ := by simp only [div_eq_mul_inv,one_mul]; ring

#print axioms dyadic_relative_order
end Erdos270Jumps
