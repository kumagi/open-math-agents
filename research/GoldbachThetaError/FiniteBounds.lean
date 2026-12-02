import PrimeBlocks
namespace GoldbachPrimeBlocks

def scale : ℕ := 16000000000
def lowLog (v : ℕ) := (v^16).log2 * 693147180
def highLog (v : ℕ) := ((v^16).log2+1) * 693147181

theorem scaled_log {v : ℕ} (hv : 0 < v) :
    (lowLog v : ℝ) ≤ scale * Real.log v ∧ scale * Real.log v ≤ (highLog v : ℝ) := by
  let k := (v^16).log2
  have h0 := Nat.log2_self_le (pow_ne_zero 16 hv.ne')
  have h1 := Nat.lt_log2_self (n := v^16)
  have ha : (2:ℝ)^k ≤ (v:ℝ)^16 := by exact_mod_cast h0
  have hb : (v:ℝ)^16 ≤ (2:ℝ)^(k+1) := by exact_mod_cast h1.le
  have h := Real.log_le_log (by positivity) ha
  have h' := Real.log_le_log (by positivity) hb
  rw [Real.log_pow,Real.log_pow] at h h'
  norm_num at h h'
  have hlo : (k:ℝ)*0.693147180 ≤ k*Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  have hhi : ((k:ℝ)+1)*Real.log 2 ≤ (k+1)*0.693147181 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  change ((k*693147180:ℕ):ℝ) ≤ (16000000000:ℝ)*Real.log v ∧
    _ ≤ (((k+1)*693147181:ℕ):ℝ)
  norm_num [scale] at ⊢
  constructor <;> linarith

structure Bounds where
  x : ℕ
  lo : ℕ
  hi : ℕ
deriving DecidableEq

def Bounds.valid (s : Bounds) : Prop :=
  (s.lo:ℝ) ≤ scale * Chebyshev.theta s.x ∧ scale * Chebyshev.theta s.x ≤ (s.hi:ℝ)

def advance (wheel len : ℕ) (s : Bounds) : Bounds :=
  let v := blockProduct wheel (s.x+1) len
  ⟨s.x+len, s.lo+lowLog v, s.hi+highLog v⟩

theorem advance_valid {wheel B len : ℕ} {s : Bounds} (h : s.valid)
    (hw : wheel = primorial B) (hB : 1 ≤ B) (ha : B ≤ s.x) (hc : s.x+len < (B+1)^2) :
    (advance wheel len s).valid := by
  have hp := primorial_block hw hB ha len hc
  have hpos := primorial_pos (s.x+len)
  rw [hp] at hpos
  obtain ⟨hl,hu⟩ := scaled_log (Nat.pos_of_mul_pos_left hpos)
  obtain ⟨hl0,hu0⟩ := h
  unfold Bounds.valid advance
  dsimp only
  rw [theta_block hw hB ha len hc,mul_add]
  push_cast
  exact ⟨add_le_add hl0 hl,add_le_add hu0 hu⟩

def fits (s t : Bounds) (w : ℕ) : Bool :=
  24*t.x*scale*w ≤ s.x*scale^2+24*s.lo*w &&
  24*t.hi*w ≤ s.x*scale^2+24*s.x*scale*w

def good (n w : ℕ) : Prop := 24*|Chebyshev.theta n-(n:ℝ)| * w ≤ n*scale

theorem fits_sound {s t : Bounds} (hs : s.valid) (ht : t.valid) {w : ℕ} (hf : fits s t w)
    {n : ℕ} (ha : s.x ≤ n) (hb : n ≤ t.x) : good n w := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hf
  have hlo : 24*(t.x:ℝ)*scale*w ≤ s.x*(scale:ℝ)^2+24*s.lo*w := by exact_mod_cast of_decide_eq_true h1
  have hhi : 24*(t.hi:ℝ)*w ≤ s.x*(scale:ℝ)^2+24*s.x*scale*w := by exact_mod_cast of_decide_eq_true h2
  have ht1 := Chebyshev.theta_mono (show (s.x:ℝ) ≤ n by exact_mod_cast ha)
  have ht2 := Chebyshev.theta_mono (show (n:ℝ) ≤ t.x by exact_mod_cast hb)
  have hsc : 0 < (scale:ℝ) := by norm_num [scale]
  have hw : (0:ℝ) ≤ w := by positivity
  have h3 := mul_le_mul_of_nonneg_right (hs.1.trans (mul_le_mul_of_nonneg_left ht1 hsc.le)) hw
  have h4 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht2 hsc.le).trans ht.2) hw
  have h5 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ t.x by exact_mod_cast hb) (mul_nonneg hsc.le hw)
  have h6 := mul_le_mul_of_nonneg_right (show (s.x:ℝ) ≤ n by exact_mod_cast ha) (mul_nonneg hsc.le hw)
  have h7 := mul_le_mul_of_nonneg_right (show (s.x:ℝ) ≤ n by exact_mod_cast ha) (sq_nonneg (scale:ℝ))
  unfold good
  apply (mul_le_mul_iff_left₀ hsc).mp
  cases le_total (Chebyshev.theta n) (n:ℝ) with
  | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; nlinarith only [hlo,h3,h5,h7]
  | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; nlinarith only [hhi,h4,h6,h7]

def run (wheel w cap : ℕ) : ℕ → Bounds → Option Bounds
  | 0, s => some s
  | k+1, s =>
    let len := min (cap-s.x) (max 8 (s.x/2500))
    let t := advance wheel len s
    if fits s t w then run wheel w cap k t else none

theorem run_sound {wheel w cap B : ℕ} (hw : wheel = primorial B) (hB : 1 ≤ B)
    (hc : cap < (B+1)^2) (fuel : ℕ) {s t : Bounds} (ha : B ≤ s.x) (hx : s.x ≤ cap)
    (hv : s.valid) (hr : run wheel w cap fuel s = some t) :
    t.valid ∧ ∀ n, s.x < n → n ≤ t.x → good n w := by
  induction fuel generalizing s with
  | zero =>
    have he : s=t := Option.some.inj hr
    subst t
    exact ⟨hv,fun n h h' => (by omega : False).elim⟩
  | succ k ih =>
    let len := min (cap-s.x) (max 8 (s.x/2500))
    let u := advance wheel len s
    have hu : u.x=s.x+len := rfl
    have hl : len ≤ cap-s.x := min_le_left ..
    have hu1 : u.x ≤ cap := by omega
    have hu2 : B ≤ u.x := by omega
    have hv' : u.valid := advance_valid hv hw hB ha (by omega)
    change (if fits s u w then run wheel w cap k u else none) = some t at hr
    split at hr
    · rename_i hfit
      obtain ⟨ht,hgood⟩ := ih hu2 hu1 hv' hr
      refine ⟨ht,fun n hn hn' => ?_⟩
      by_cases hh : n ≤ u.x
      · exact fits_sound hv hv' hfit hn.le hh
      · exact hgood n (by omega) hn'
    · contradiction

end GoldbachPrimeBlocks
