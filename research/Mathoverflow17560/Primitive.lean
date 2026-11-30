import Bounded

/-! A minimal two-base counterexample has neither a common base shift nor a common power. -/

namespace TwoBases

def Counterexample (x : ℝ) (m n : ℕ) : Prop :=
  (2 : ℝ)^x = m ∧ (3 : ℝ)^x = n ∧ ¬∃ j : ℕ, x = j

private theorem counterexample_pos {x : ℝ} {m n : ℕ}
    (h : Counterexample x m n) : 0 < x := by
  by_contra! hx
  have hpos : (0 : ℝ) < m := h.1 ▸ Real.rpow_pos_of_pos (by norm_num) x
  have hle : (m : ℝ) ≤ 1 := h.1 ▸
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) hx
  have hm : m = 1 := by
    have hlo : 0 < m := by exact_mod_cast hpos
    have hhi : m ≤ 1 := by exact_mod_cast hle
    omega
  apply h.2.2
  refine ⟨0, (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ)<2)).injective ?_⟩
  rw [h.1, hm]
  norm_num

private theorem root_exponent {b x : ℝ} (hb : 0 < b) {a d : ℕ} (hd : d ≠ 0)
    (h : b^x = ((a^d : ℕ) : ℝ)) : b^(x/d) = (a : ℝ) := by
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  apply (pow_left_inj₀ (Real.rpow_nonneg hb.le _) (Nat.cast_nonneg a) hd).mp
  rw [← Real.rpow_mul_natCast hb.le, div_mul_cancel₀ _ hdn, h, Nat.cast_pow]

/-- Every counterexample can be chosen positive and primitive under both reductions. -/
theorem exists_primitive (h : ∃ (x : ℝ) (m n : ℕ), Counterexample x m n) :
    ∃ (x : ℝ) (m n : ℕ), Counterexample x m n ∧ 0 < x ∧
      ¬ (2 ∣ m ∧ 3 ∣ n) ∧
      ∀ d : ℕ, 1 < d → ¬ ∃ a b : ℕ, a^d = m ∧ b^d = n := by
  classical
  let candidates (m : ℕ) := ∃ x n, Counterexample x m n
  have hex : ∃ m, candidates m := by obtain ⟨x,m,n,hx⟩ := h; exact ⟨m,x,n,hx⟩
  let m := Nat.find hex
  obtain ⟨x,n,hx⟩ := Nat.find_spec hex
  change Counterexample x m n at hx
  have hp := counterexample_pos hx
  have hmin (m' : ℕ) (hc : candidates m') : m ≤ m' := Nat.find_min' hex hc
  refine ⟨x,m,n,hx,hp,?_⟩
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have h2 : (2 : ℝ)^(x-1) = a := by
      rw [Real.rpow_sub_one (by norm_num), hx.1, ha, Nat.cast_mul]
      norm_num
    have h3 : (3 : ℝ)^(x-1) = b := by
      rw [Real.rpow_sub_one (by norm_num), hx.2.1, hb, Nat.cast_mul]
      norm_num
    have hnon : ¬∃ j : ℕ, x-1 = j := by
      rintro ⟨j,hj⟩
      exact hx.2.2 ⟨j+1, by push_cast; linarith⟩
    have hsmall := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ)<2)
      (show x-1 < x by linarith))
    change (2 : ℝ)^(x-1) < (2 : ℝ)^x at hsmall
    rw [h2, hx.1] at hsmall
    exact (not_lt_of_ge (hmin a ⟨x-1,b,h2,h3,hnon⟩)) (by exact_mod_cast hsmall)
  · intro d hd
    rintro ⟨a,b,ha,hb⟩
    have hd0 : d ≠ 0 := by omega
    have h2 := root_exponent (b := 2) (by norm_num) (a := a) hd0 (ha.symm ▸ hx.1)
    have h3 := root_exponent (b := 3) (by norm_num) (a := b) hd0 (hb.symm ▸ hx.2.1)
    have hdr : (1 : ℝ) < d := by exact_mod_cast hd
    have hdn : (d : ℝ) ≠ 0 := by positivity
    have hnon : ¬∃ j : ℕ, x/d = j := by
      rintro ⟨j,hj⟩
      refine hx.2.2 ⟨j*d, ?_⟩
      rw [Nat.cast_mul, ← hj, div_mul_cancel₀ _ hdn]
    have hs := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ)<2)
      (div_lt_self hp hdr))
    change (2 : ℝ)^(x/d) < (2 : ℝ)^x at hs
    rw [h2, hx.1] at hs
    exact (not_lt_of_ge (hmin a ⟨x/d,b,h2,h3,hnon⟩)) (by exact_mod_cast hs)

end TwoBases

#print axioms TwoBases.exists_primitive
