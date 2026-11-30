import Mathlib

/-! Dense sets of parameters meeting each interval target infinitely often. -/

namespace SelfPowerSine

open Set

noncomputable def target (n : ℕ) (l r : ℝ) : Set ℝ :=
  ⋃ z : ℤ, Ioo (((z:ℝ)+l)/(n:ℝ)^n) (((z:ℝ)+r)/(n:ℝ)^n)

noncomputable def lateTarget (N : ℕ) (l r : ℕ → ℝ) : Set ℝ :=
  ⋃ n : ℕ, ⋃ _ : max N 2 ≤ n, target n (l n) (r n)

theorem target_open (n : ℕ) (l r : ℝ) :
    IsOpen (target n l r) :=
  isOpen_iUnion fun _ => isOpen_Ioo

theorem lateTarget_open (N : ℕ) (l r : ℕ → ℝ) :
    IsOpen (lateTarget N l r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => target_open _ _ _

theorem lateTarget_dense (N : ℕ) {l r : ℕ → ℝ}
    (h : ∀ n, 2 ≤ n → 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1) :
    Dense (lateTarget N l r) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1/ε)
  let n := max (max N 2) m
  have hn : 2 ≤ n := (le_max_right N 2).trans (le_max_left _ _)
  let u : ℝ := (n:ℝ)^n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnu : (n:ℝ) ≤ u := by
    change (n:ℝ) ≤ (n:ℝ)^n
    calc
      (n:ℝ) = (n:ℝ)^1 := (pow_one _).symm
      _ ≤ (n:ℝ)^n := pow_le_pow_right₀ hn' (by omega)
  have hmu : (m:ℝ) ≤ u := (Nat.cast_le.mpr (le_max_right _ _)).trans hnu
  have hu : 0 < u := zero_lt_one.trans_le (hn'.trans hnu)
  have hεu : 1 < ε*u := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp (hm.trans_le hmu)
  let z := ⌊u*x⌋
  let mid := (l n+r n)/2
  let y := ((z:ℝ)+mid)/u
  have hmid := h n hn
  have hz1 : (z:ℝ) ≤ u*x := Int.floor_le _
  have hz2 : u*x < (z:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    have he : y-x = ((z:ℝ)+mid-u*x)/u := by
      dsimp [y]
      ring_nf
      field_simp
    rw [he, abs_div, abs_of_pos hu, div_lt_iff₀ hu]
    apply lt_trans _ hεu
    apply abs_lt.mpr
    dsimp [mid]
    constructor <;> linarith [hmid.1, hmid.2.1, hmid.2.2]
  · refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_max_left _ _, ?_⟩⟩
    refine mem_iUnion.mpr ⟨z, ?_⟩
    dsimp [y, mid]
    constructor <;> apply (div_lt_div_iff_of_pos_right hu).mpr <;> linarith [hmid.2.1]

noncomputable def infinitelyOftenTarget (l r : ℕ → ℝ) : Set ℝ :=
  ⋂ N : ℕ, lateTarget N l r

theorem infinitelyOftenTarget_dense {l r : ℕ → ℝ}
    (h : ∀ n, 2 ≤ n → 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1) :
    Dense (infinitelyOftenTarget l r) :=
  dense_iInter_of_isOpen (fun N => lateTarget_open N l r) (fun N => lateTarget_dense N h)

theorem infinitelyOftenTarget_isGδ (l r : ℕ → ℝ) :
    IsGδ (infinitelyOftenTarget l r) :=
  IsGδ.iInter fun N => (lateTarget_open N l r).isGδ

theorem target_interval {n : ℕ} (hn : 2 ≤ n) {l r α : ℝ} (h : α ∈ target n l r) :
    ∃ z : ℤ, (z:ℝ)+l < α*(n:ℝ)^n ∧ α*(n:ℝ)^n < (z:ℝ)+r := by
  obtain ⟨z, hz⟩ := mem_iUnion.mp h
  have hp : (0:ℝ) < (n:ℝ)^n := pow_pos (by exact_mod_cast (show 0 < n by omega)) _
  exact ⟨z, (div_lt_iff₀ hp).mp hz.1, (lt_div_iff₀ hp).mp hz.2⟩

end SelfPowerSine

#print axioms SelfPowerSine.infinitelyOftenTarget_dense
