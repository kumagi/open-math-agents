import Mathlib
import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3

/-!
# Exact fixed-point phase-window checker

This file proves the soundness of the integer part of the certificate.
The two real constant enclosures are explicit hypotheses.
-/

namespace ArctanWindow

open scoped Nat BigOperators Topology

/-- One stage uses a common floor for the endpoints. For candidate indices
the fixed-point interval must be disjoint from the required open window. -/
def stage (scale bound lo hi : ℕ) : Bool :=
  let n := lo / scale
  decide (hi / scale = n) &&
    (if 64 ≤ n ∧ n ≤ bound then
      decide (8 * n * hi ≤ scale * (8 * n * n + 4 * n + 1) ∨
        scale * (6 * n * n + 3 * n + 2) ≤ 6 * n * lo)
    else true)

/-- Check a prescribed number of stages and a final bound above the search range. -/
def check (scale bound ratioLo ratioHi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (scale * (bound + 1) ≤ lo)
  | count + 1, lo, hi => stage scale bound lo hi &&
    check scale bound ratioLo ratioHi count (lo * ratioLo / scale) ((hi * ratioHi) ⌈/⌉ scale)

private theorem enclose_mul {scale lo hi ratioLo ratioHi : ℕ} {t a : ℝ} (hs : 0 < scale)
    (ht : 0 ≤ t) (ha : 0 ≤ a)
    (h₁ : (lo : ℝ) ≤ scale * t) (h₂ : (scale : ℝ) * t ≤ hi)
    (h₃ : (ratioLo : ℝ) ≤ scale * a) (h₄ : (scale : ℝ) * a ≤ ratioHi) :
    (((lo * ratioLo / scale : ℕ) : ℝ) ≤ scale * (t * a)) ∧
      ((scale : ℝ) * (t * a) ≤ ((hi * ratioHi ⌈/⌉ scale : ℕ) : ℝ)) := by
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  constructor
  · apply le_of_mul_le_mul_right ?_ hsR
    calc
      _ ≤ (lo : ℝ) * ratioLo := by exact_mod_cast Nat.div_mul_le_self (lo * ratioLo) scale
      _ ≤ ((scale : ℝ) * t) * ((scale : ℝ) * a) :=
        mul_le_mul h₁ h₃ (Nat.cast_nonneg _) (mul_nonneg hsR.le ht)
      _ = _ := by ring
  · apply le_of_mul_le_mul_right ?_ hsR
    calc
      _ = ((scale : ℝ) * t) * ((scale : ℝ) * a) := by ring
      _ ≤ (hi : ℝ) * ratioHi :=
        mul_le_mul h₂ h₄ (mul_nonneg hsR.le ha) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hh : hi * ratioHi ≤ scale * ((hi * ratioHi) ⌈/⌉ scale) :=
          le_smul_ceilDiv (b := hi * ratioHi) hs
        simpa only [mul_comm] using
          (by exact_mod_cast hh :
            (hi : ℝ) * ratioHi ≤ scale * ((hi * ratioHi ⌈/⌉ scale : ℕ) : ℝ))

private theorem stage_sound {scale bound lo hi n : ℕ} {t : ℝ}
    (hs : 0 < scale) (h₁ : (lo : ℝ) ≤ scale * t) (h₂ : (scale : ℝ) * t ≤ hi)
    (h : stage scale bound lo hi = true) (h64 : 64 ≤ n) (hN : n ≤ bound)
    (hfloor : ⌊t⌋₊ = n) (ht : 0 ≤ t)
    (ha : (n : ℝ) + 1/2 + 1/(8*(n : ℝ)) < t)
    (hb : t < (n : ℝ) + 1/2 + 1/(3*(n : ℝ))) : False := by
  let m := lo / scale
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  rw [stage, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hdiv, htest⟩
  have hLo : (m : ℝ) ≤ t := by
    apply le_of_mul_le_mul_right ?_ hsR
    have hL : (m : ℝ) * scale ≤ lo := by exact_mod_cast Nat.div_mul_le_self lo scale
    rw [mul_comm t]
    exact hL.trans h₁
  have hHi : t < (m : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_right ?_ hsR.le
    have hlt : hi / scale < m + 1 := by change hi / scale = m at hdiv; omega
    have hh : hi < (m + 1) * scale := (Nat.div_lt_iff_lt_mul hs).mp hlt
    rw [mul_comm t]
    exact h₂.trans_lt (by exact_mod_cast hh)
  have hmn : m = n := by
    rw [← hfloor]
    exact (Nat.floor_eq_iff ht).mpr ⟨hLo, hHi⟩ |>.symm
  change (if 64 ≤ m ∧ m ≤ bound then
    decide (8 * m * hi ≤ scale * (8 * m * m + 4 * m + 1) ∨
      scale * (6 * m * m + 3 * m + 2) ≤ 6 * m * lo)
    else true) = true at htest
  rw [hmn, if_pos ⟨h64,hN⟩, decide_eq_true_eq] at htest
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases htest with hl | hu
  · have hLa : (8 * (n : ℝ) * n + 4*n + 1) < (8 * n) * t := by
      have e := (div_lt_iff₀ (by positivity : 0 < 8*(n : ℝ))).mp
        (show 1/(8*(n : ℝ)) < t - ((n : ℝ)+1/2) by linarith)
      nlinarith only [e]
    have hI : (8 * (n : ℝ)) * hi ≤ scale * (8 * (n : ℝ) * n + 4*n + 1) := by exact_mod_cast hl
    have hT := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8 * (n : ℝ) by positivity)
    have hS := mul_lt_mul_of_pos_left hLa hsR
    nlinarith only [hI,hT,hS]
  · have hUa : 6 * (n : ℝ) * t < 6 * (n : ℝ) * n + 3*n + 2 := by
      have e := (lt_div_iff₀ (by positivity : 0 < 3*(n : ℝ))).mp
        (show t - ((n : ℝ)+1/2) < 1/(3*(n : ℝ)) by linarith)
      nlinarith only [e]
    have hI : (scale : ℝ) * (6 * (n : ℝ) * n + 3*n + 2) ≤ (6 * (n : ℝ)) * lo := by
      exact_mod_cast hu
    have hT := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 6 * (n : ℝ) by positivity)
    have hS := mul_lt_mul_of_pos_left hUa hsR
    nlinarith only [hI,hT,hS]

/-- A passing exact integer check excludes every window, even at phases
after the last verified stage. -/
theorem check_sound {scale bound ratioLo ratioHi count lo hi n : ℕ} {t a : ℝ}
    (hs : 0 < scale) (ht : 0 ≤ t) (ha : 1 ≤ a)
    (h₁ : (lo : ℝ) ≤ scale * t) (h₂ : (scale : ℝ) * t ≤ hi)
    (h₃ : (ratioLo : ℝ) ≤ scale * a) (h₄ : (scale : ℝ) * a ≤ ratioHi)
    (h : check scale bound ratioLo ratioHi count lo hi = true) (h64 : 64 ≤ n) (hn : n ≤ bound)
    (j : ℕ) (hf : ⌊t * a^j⌋₊ = n) :
    ¬ ((n : ℝ) + 1/2 + 1/(8*(n : ℝ)) < t*a^j ∧
      t*a^j < (n : ℝ) + 1/2 + 1/(3*(n : ℝ))) := by
  induction count generalizing t lo hi j with
  | zero =>
    intro _
    have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
    have hstop : (scale : ℝ) * ((bound : ℝ) + 1) ≤ lo := by
      exact_mod_cast (of_decide_eq_true h : scale * (bound + 1) ≤ lo)
    have hbound : (bound : ℝ) + 1 ≤ t := le_of_mul_le_mul_left (hstop.trans h₁) hsR
    have hlo : (bound : ℝ)+1 ≤ t*a^j := hbound.trans (le_mul_of_one_le_right ht (one_le_pow₀ ha))
    have hhi : t*a^j < (n : ℝ)+1 := by
      have hpos : 0 ≤ t*a^j := mul_nonneg ht (pow_nonneg (by linarith) _)
      exact ((Nat.floor_eq_iff hpos).mp hf).2
    have hnR : (n : ℝ) ≤ bound := by exact_mod_cast hn
    linarith
  | succ count ih =>
    rw [check, Bool.and_eq_true] at h
    rcases j with _ | j
    · simp only [pow_zero, mul_one] at hf ⊢
      intro hw
      exact stage_sound hs h₁ h₂ h.1 h64 hn hf ht hw.1 hw.2
    · have enclosures := enclose_mul hs ht (by linarith) h₁ h₂ h₃ h₄
      have he : t*a^(j+1) = (t*a)*a^j := by rw [pow_succ']; ring
      rw [he] at hf ⊢
      exact ih (mul_nonneg ht (by linarith)) enclosures.1 enclosures.2 h.2 j hf


open Arxiv.«2607.05739»

/-- The explicit phase constant used in the merged R3 theorem. -/
noncomputable def phaseConstant : ℝ :=
  (-Real.log (1/2)) - ∑' k : ℕ,
    (fun x : ℝ => Real.log (1+x/2) - Real.log (1-x/2) - Real.arctan x) (1/((k:ℝ)+1))

/-- Combine the integer certificate with the analytic phase window from R3.
The numerical enclosures of the two real constants are the only
analytic inputs beyond the previously checked R3 result. -/
theorem no_integer_of_checked {scale bound ratioLo ratioHi count lo hi : ℕ}
    (hs : 0 < scale) (hstart : hi < scale)
    (h₁ : (lo : ℝ) ≤ scale * Real.exp (-phaseConstant))
    (h₂ : (scale : ℝ) * Real.exp (-phaseConstant) ≤ hi)
    (h₃ : (ratioLo : ℝ) ≤ scale * Real.exp (Real.pi/2))
    (h₄ : (scale : ℝ) * Real.exp (Real.pi/2) ≤ ratioHi)
    (h : check scale bound ratioLo ratioHi count lo hi = true) :
    ∀ n, 5 ≤ n → n ≤ bound → ¬ IsIntegerValue n := by
  intro n hn hN
  by_cases h64 : 64 ≤ n
  · rintro ⟨m,hm⟩
    obtain ⟨j,_,hf,_,hl,hu,_⟩ := ArctanPhase.explicit_location hn hm
    let a := Real.exp (Real.pi/2)
    let t := Real.exp (-phaseConstant)
    let phase := Real.exp ((j:ℝ)*(Real.pi/2) - phaseConstant)
    change ⌊phase⌋₊ = n at hf
    change (n : ℝ)+1/2+1/(8*(n:ℝ)) < phase at hl
    change phase < (n : ℝ)+1/2+1/(3*(n:ℝ)) at hu
    have ht0 : 0 < t := Real.exp_pos _
    have ha : 1 ≤ a := by
      unfold a
      exact Real.one_le_exp_iff.mpr (by positivity)
    have hj : 0 ≤ j := by
      by_contra! hneg
      have hjR : (j : ℝ) ≤ 0 := by exact_mod_cast hneg.le
      have hnonpos : (j : ℝ) * (Real.pi/2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hjR (by positivity)
      have hp : phase ≤ t := by
        apply Real.exp_le_exp.mpr
        linarith only [hnonpos]
      have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
      have ht1 : t < 1 := by
        apply lt_of_mul_lt_mul_left ?_ hsR.le
        simpa using h₂.trans_lt (show (hi:ℝ) < scale by exact_mod_cast hstart)
      have hlow := ((Nat.floor_eq_iff (Real.exp_nonneg _)).mp hf).1
      have hnR : (64 : ℝ) ≤ n := by exact_mod_cast h64
      linarith only [hnR,hlow,hp,ht1]
    have heq : phase = t * a^j.toNat := by
      dsimp [phase,t,a]
      have hjc : (j:ℝ) = (j.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj).symm
      rw [hjc, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, mul_comm]
    rw [heq] at hf hl hu
    exact check_sound hs ht0.le ha h₁ h₂ h₃ h₄ h h64 hN j.toNat hf ⟨hl,hu⟩
  · have hlt : n < 64 := by omega
    interval_cases n <;> decide +kernel

end ArctanWindow

#print axioms ArctanWindow.check_sound
#print axioms ArctanWindow.no_integer_of_checked
