import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
import Mathlib

namespace GoldbachPrimeBlocks
open Finset

theorem prime_iff_coprime {n B : ℕ} (hB : 1 ≤ B) (hn : B < n) (hc : n < (B+1)^2) :
    n.Prime ↔ n.Coprime (primorial B) := by
  constructor
  · intro hp
    rw [hp.coprime_iff_not_dvd,hp.dvd_primorial_iff]
    omega
  · intro h
    by_contra hh
    have hmf := Nat.minFac_sq_le_self (by omega : 0 < n) hh
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd : n.minFac ≤ B := by_contra fun h' => by
      have ht : B+1 ≤ n.minFac := by omega
      have := Nat.pow_le_pow_left ht 2
      omega
    have hd1 := h.coprime_dvd_left (Nat.minFac_dvd n)
    have hd2 := hp.dvd_primorial_iff.mpr hd
    exact (hp.coprime_iff_not_dvd.mp hd1) hd2

def blockProduct (wheel start : ℕ) : ℕ → ℕ
  | 0 => 1
  | len + 1 => blockProduct wheel start len *
      (if Nat.gcd (start+len) wheel = 1 then start+len else 1)

private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, primorial_eq_prod_primesLE]
  split_ifs with hp
  · rw [prod_insert (Nat.notMem_primesLE n), mul_comm]
  · simp

theorem primorial_block {wheel B a : ℕ} (hw : wheel = primorial B) (hB : 1 ≤ B) (ha : B ≤ a)
    (len : ℕ) (hc : a+len < (B+1)^2) :
    primorial (a+len) = primorial a * blockProduct wheel (a+1) len := by
  induction len with
  | zero => simp [blockProduct]
  | succ k ih =>
    rw [Nat.add_succ, primorial_step, ih (by omega), blockProduct, mul_assoc]
    have he : a+1+k = a+k+1 := by omega
    rw [he]
    have hp := prime_iff_coprime hB (by omega : B < a+k+1) (by omega : a+k+1 < (B+1)^2)
    by_cases hpr : (a+k+1).Prime
    · simp [hpr,hw, (hp.mp hpr : Nat.gcd (a+k+1) (primorial B) = 1)]
    · have hng : Nat.gcd (a+k+1) (primorial B) ≠ 1 := fun h => hpr (hp.mpr h)
      simp [hpr,hw,hng]

theorem theta_block {wheel B a : ℕ} (hw : wheel = primorial B) (hB : 1 ≤ B) (ha : B ≤ a)
    (len : ℕ) (hc : a+len < (B+1)^2) :
    Chebyshev.theta (a+len : ℕ) = Chebyshev.theta a +
      Real.log (blockProduct wheel (a+1) len : ℕ) := by
  have h := primorial_block hw hB ha len hc
  have hb : 0 < blockProduct wheel (a+1) len := by
    have hh := primorial_pos (a+len)
    rw [h] at hh
    exact Nat.pos_of_mul_pos_left hh
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial]
  rw [Nat.floor_natCast,Nat.floor_natCast,h,Nat.cast_mul,Real.log_mul] <;>
    exact_mod_cast (by first | exact (primorial_pos a).ne' | exact hb.ne')

end GoldbachPrimeBlocks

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

namespace GoldbachPrimeBlocks
open Finset

def term (d : ℕ) : ℕ :=
  if 2 ≤ d ∧ Odd d then highLog d / Nat.totient d + 1 else 0

def weightBound : ℕ → ℕ
  | 0 => 0
  | i+1 => weightBound i + term (i+1)

theorem weightBound_eq (t : ℕ) : weightBound t = ∑ d ∈ range (t+1), term d := by
  induction t with
  | zero => simp [weightBound,term]
  | succ k ih => rw [weightBound,ih, sum_range_succ (n := k+1)]

private theorem term_upper {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) :
    (scale:ℝ) * (|(ArithmeticFunction.moebius d : ℝ)| * Real.log d / Nat.totient d) ≤ term d := by
  have hφ : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  have hφ' : 0 < (Nat.totient d : ℝ) := by exact_mod_cast hφ
  have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have ha := mul_le_mul_of_nonneg_right hm (Real.log_natCast_nonneg d)
  have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg scale (α := ℝ))
  have hc := (scaled_log (by omega : 0 < d)).2
  have hint : highLog d < (highLog d / d.totient + 1)*d.totient :=
    (Nat.div_lt_iff_lt_mul hφ).mp (by omega)
  have hi : (highLog d:ℝ) ≤ ((highLog d / d.totient : ℕ)+1:ℕ)* (d.totient:ℝ) := by exact_mod_cast hint.le
  push_cast at hi
  rw [← mul_div_assoc, div_le_iff₀ hφ']
  simp only [term, if_pos (And.intro hd ho)]
  simpa only [Nat.cast_add,Nat.cast_one] using
    (hb.trans (by simpa only [one_mul] using hc.trans hi))

theorem weight_upper (D t : ℕ) (ht : D ≤ t) :
    (scale:ℝ) * (∑ d ∈ (Icc 2 D).filter Odd, |(ArithmeticFunction.moebius d:ℝ)| *
      Real.log d / Nat.totient d) ≤ weightBound t := by
  rw [weightBound_eq,Nat.cast_sum,mul_sum]
  apply le_trans (sum_le_sum (fun d hd => term_upper (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2))
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    have hh := (mem_Icc.mp (mem_filter.mp hd).1).2
    exact mem_range.mpr (by omega)
  · intros; positivity

def cutoff (a b : ℕ) := Nat.sqrt (b / a.sqrt.sqrt)
theorem cutoff_le {a b n : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n) (hb : n ≤ b) :
    Nat.sqrt (n / n.sqrt.sqrt) ≤ cutoff a b := by
  apply Nat.sqrt_le_sqrt
  have h : 1 ≤ a.sqrt := Nat.le_sqrt.mpr (by omega)
  have h' : 1 ≤ a.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
  exact Nat.div_le_div hb (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt ha')) (by omega)

def target (n : ℕ) : Prop :=
  |Chebyshev.theta n - (n:ℝ)| *
    (∑ d ∈ (Icc 2 (cutoff n n)).filter Odd, |(ArithmeticFunction.moebius d:ℝ)| *
      Real.log d / Nat.totient d) ≤ (n:ℝ)/24

theorem target_of_good {a b n w : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n) (hb : n ≤ b)
    (hg : good n w) (hw : weightBound (cutoff a b) ≤ w) : target n := by
  have hh := weight_upper _ _ (cutoff_le ha ha' hb)
  have hh' := hh.trans (show (weightBound (cutoff a b):ℝ) ≤ w by exact_mod_cast hw)
  have h := mul_le_mul_of_nonneg_left hh' (abs_nonneg (Chebyshev.theta n-(n:ℝ)))
  unfold good at hg
  unfold target cutoff
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<scale by norm_num [scale])).mp
  nlinarith only [h,hg]

end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks

theorem next_wheel {v q B t : ℕ} (hv : v=primorial B) (hB : 1 ≤ B) (ht : B ≤ t)
    (hc : t < (B+1)^2) (hcalc : q=v*blockProduct v (B+1) (t-B)) : q=primorial t := by
  have hh := primorial_block hv hB (le_refl B) (t-B) (by omega)
  rw [show B+(t-B)=t by omega,← hv] at hh
  exact hcalc.trans hh.symm

theorem initial_bounds {B wheel lo hi : ℕ} (hw : wheel = primorial B)
    (hl : lowLog wheel = lo) (hu : highLog wheel = hi) : (Bounds.mk B lo hi).valid := by
  unfold Bounds.valid
  dsimp only
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast,← hw,← hl,← hu]
  exact scaled_log (hw ▸ primorial_pos B)

theorem seed_step {wheel B len : ℕ} {s t : Bounds} (hw : wheel = primorial B) (hB : 1 ≤ B)
    (ha : B ≤ s.x) (hc : s.x+len < (B+1)^2) (hh : advance wheel len s=t) :
    s.valid → t.valid := fun hv => hh ▸ advance_valid hv hw hB ha hc

def Span (s t : Bounds) : Prop :=
  s.valid → t.valid ∧ ∀ n, s.x < n → n ≤ t.x → target n

theorem span_trans {s t u : Bounds} (hst : Span s t) (htu : Span t u) : Span s u := by
  intro hs
  obtain ⟨ht,h1⟩ := hst hs
  obtain ⟨hu,h2⟩ := htu ht
  exact ⟨hu,fun n h h' => if hh : n ≤ t.x then h1 n h hh else h2 n (by omega) h'⟩

theorem span_run {wheel w fuel B : ℕ} {s t : Bounds} (hw : wheel = primorial B) (hB : 1 ≤ B)
    (ha : B ≤ s.x) (hx : s.x ≤ t.x) (hc : t.x < (B+1)^2)
    (hweight : weightBound (cutoff s.x t.x) ≤ w)
    (hcpt : run wheel w t.x fuel s = some t) : Span s t := by
  intro hs
  obtain ⟨ht, hgood⟩ := run_sound hw hB hc fuel ha hx hs hcpt
  exact ⟨ht,fun n hl hu => target_of_good (by omega : 1 ≤ s.x) hl.le hu (hgood n hl hu) hweight⟩

end GoldbachPrimeBlocks

/-! Verify the proposed logarithmic increments using the literal interval
endpoints in each trace. This avoids re-evaluating earlier prime products
when checking the next interval. -/
namespace GoldbachPrimeBlocks

def certLog (v k : ℕ) : Bool := decide (2^k ≤ v^16) && decide (v^16 < 2^(k+1))

private lemma certLog_sound {v k : ℕ} (h : certLog v k) : (v^16).log2=k := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  have hl' : 2^k ≤ v^16 := of_decide_eq_true hl
  have hp : 0<v^16 := lt_of_lt_of_le (by positivity : 0<2^k) hl'
  exact (Nat.log2_eq_iff hp.ne').mpr ⟨hl',of_decide_eq_true hu⟩

def traceRun (wheel w : ℕ) : List (ℕ × ℕ) → Bounds → Option Bounds
  | [], s => some s
  | (b,k) :: rest, s =>
    let t : Bounds := ⟨b, s.lo + k*693147180, s.hi + (k+1)*693147181⟩
    if s.x ≤ b && certLog (blockProduct wheel (s.x+1) (b-s.x)) k && fits s t w
    then traceRun wheel w rest t else none

theorem trace_sound {wheel w B cap : ℕ} (hw : wheel = primorial B) (hB : 1 ≤ B)
    (hc : cap < (B+1)^2) (rows : List (ℕ × ℕ)) {s u : Bounds}
    (ha : B ≤ s.x) (hv : s.valid) (hrows : ∀ r ∈ rows, r.1 ≤ cap)
    (hr : traceRun wheel w rows s = some u) :
    u.valid ∧ ∀ n, s.x < n → n ≤ u.x → good n w := by
  induction rows generalizing s with
  | nil =>
    have he : s=u := Option.some.inj hr
    subst u
    exact ⟨hv,fun n hn hn' => (by omega : False).elim⟩
  | cons row rows ih =>
    obtain ⟨b,k⟩ := row
    let t : Bounds := ⟨b,s.lo+k*693147180,s.hi+(k+1)*693147181⟩
    change (if decide (s.x ≤ b) && certLog (blockProduct wheel (s.x+1) (b-s.x)) k && fits s t w
      then traceRun wheel w rows t else none) = some u at hr
    split at hr
    · rename_i h
      obtain ⟨hab,hlog,hfit⟩ : s.x ≤ b ∧
          certLog (blockProduct wheel (s.x+1) (b-s.x)) k ∧ fits s t w := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
      have hk := certLog_sound hlog
      have hb := hrows (b,k) (by simp)
      have hs : s.x+(b-s.x)=b := by omega
      have ht : advance wheel (b-s.x) s = t := by
        simp only [advance,t,lowLog,highLog,hk,hs]
      have htv := ht ▸ advance_valid hv hw hB ha (by omega : s.x+(b-s.x)<(B+1)^2)
      have hat : B ≤ t.x := ha.trans hab
      obtain ⟨hu,hh⟩ := ih hat htv (fun r hmem => hrows r (List.mem_cons_of_mem _ hmem)) hr
      exact ⟨hu,fun n hl hu => if h : n ≤ t.x then fits_sound hv htv hfit hl.le h else hh n (by omega) hu⟩
    · contradiction

def traceCheck (wheel w cap : ℕ) (rows : List (ℕ × ℕ)) (s t : Bounds) : Bool :=
  rows.all (fun r => decide (r.1 ≤ cap)) && decide (traceRun wheel w rows s = some t)

theorem span_trace {wheel w B : ℕ} {rows : List (ℕ × ℕ)} {s t : Bounds}
    (hw : wheel = primorial B) (hB : 1 ≤ B) (ha : B ≤ s.x)
    (hc : t.x < (B+1)^2) (hweight : weightBound (cutoff s.x t.x) ≤ w)
    (h : traceCheck wheel w t.x rows s t) : Span s t := by
  obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
  intro hs
  obtain ⟨ht,hg⟩ := trace_sound hw hB hc rows ha hs
    (fun r hmem => of_decide_eq_true ((List.all_eq_true.mp hb) r hmem)) (of_decide_eq_true hr)
  exact ⟨ht,fun n hl hu => target_of_good (by omega : 1 ≤ s.x) hl.le hu (hg n hl hu) hweight⟩

theorem weight_tick {i s t : ℕ} (hs : weightBound i = s) (h : s+term (i+1)=t) :
    weightBound (i+1) = t := by rw [weightBound,hs,h]

theorem weight_at {a b d w : ℕ} (h : cutoff a b=d) (hw : weightBound d=w) :
    weightBound (cutoff a b) ≤ w := by rw [h,hw]

end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wheel2 : 2 = primorial 2 := primorial_two.symm
def wheelValue7 : ℕ := 210
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wheel7 : wheelValue7 = primorial 7 :=
  next_wheel wheel2 (by decide) (by decide) (by decide) (by decide +kernel)

def wheelValue47 : ℕ := 614889782588491410
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wheel47 : wheelValue47 = primorial 47 :=
  next_wheel wheel7 (by decide) (by decide) (by decide) (by decide +kernel)

def wheelValue2236 : ℕ := 329449451006812784947155047562287917507780159093130099716179788800453927000534567855571484397121716156823035669223983732606306018930177367184608840124215296408786770278935170616873788530486606313217933540864768133710876509202083831539310578372090334057825652928307314629830901746143002716933273340139602579249181379211962365918746829576875197529355621448618291436045315625210628403151917633823825702631679046917314605282848654318952277182449367235352519650360229800380854277297024677232264144960354922822263631937121335272630539983699830886867905366678284217987831051045024197709217761358909692875047606622717125162063780933371858755045762695285533094440228733112147815023540295182997027262526820597251102111613849081150149214875386225111433048006969758652776452562006413416244318246992491048698921110478336518927043140605789602723722942952778436449676858207360897790654221110891404120862979067593690437761047286480525825012162818303630
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wheel2236 : wheelValue2236 = primorial 2236 :=
  next_wheel wheel47 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start2236 : (⟨2236, 34465357231140, 34466050428044⟩ : Bounds).valid :=
  initial_bounds wheel2236 (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start3260 : (⟨3260, 50909580929460, 50910967297269⟩ : Bounds).valid :=
  seed_step (s := ⟨2236, 34465357231140, 34466050428044⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start2236
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start4284 : (⟨4284, 67640767560300, 67642847099428⟩ : Bounds).valid :=
  seed_step (s := ⟨3260, 50909580929460, 50910967297269⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start3260
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start5308 : (⟨5308, 83234499668760, 83237272377566⟩ : Bounds).valid :=
  seed_step (s := ⟨4284, 67640767560300, 67642847099428⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start4284
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start6332 : (⟨6332, 100016286043740, 100019751923938⟩ : Bounds).valid :=
  seed_step (s := ⟨5308, 83234499668760, 83237272377566⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start5308
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start7356 : (⟨7356, 115980851893500, 115985010943911⟩ : Bounds).valid :=
  seed_step (s := ⟨6332, 100016286043740, 100019751923938⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start6332
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start8380 : (⟨8380, 132054934997700, 132059787218482⟩ : Bounds).valid :=
  seed_step (s := ⟨7356, 115980851893500, 115985010943911⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start7356
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start9404 : (⟨9404, 148640560720740, 148646106112631⟩ : Bounds).valid :=
  seed_step (s := ⟨8380, 132054934997700, 132059787218482⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start8380
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start10428 : (⟨10428, 165126373249860, 165132611812716⟩ : Bounds).valid :=
  seed_step (s := ⟨9404, 148640560720740, 148646106112631⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start9404
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start11452 : (⟨11452, 180897551036400, 180904482769190⟩ : Bounds).valid :=
  seed_step (s := ⟨10428, 165126373249860, 165132611812716⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start10428
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start12476 : (⟨12476, 196973020434960, 196980645338123⟩ : Bounds).valid :=
  seed_step (s := ⟨11452, 180897551036400, 180904482769190⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start11452
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start13500 : (⟨13500, 213943342842900, 213951660917727⟩ : Bounds).valid :=
  seed_step (s := ⟨12476, 196973020434960, 196980645338123⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start12476
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start14524 : (⟨14524, 229218227248560, 229227238492605⟩ : Bounds).valid :=
  seed_step (s := ⟨13500, 213943342842900, 213951660917727⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start13500
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start15548 : (⟨15548, 246605824258860, 246615528675171⟩ : Bounds).valid :=
  seed_step (s := ⟨14524, 229218227248560, 229227238492605⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start14524
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start16572 : (⟨16572, 262872602279100, 262882999866060⟩ : Bounds).valid :=
  seed_step (s := ⟨15548, 246605824258860, 246615528675171⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start15548
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start17596 : (⟨17596, 279090166849560, 279101257607098⟩ : Bounds).valid :=
  seed_step (s := ⟨16572, 262872602279100, 262882999866060⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start16572
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start18620 : (⟨18620, 295874032666080, 295885816595013⟩ : Bounds).valid :=
  seed_step (s := ⟨17596, 279090166849560, 279101257607098⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start17596
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start19644 : (⟨19644, 311019991696260, 311032468794225⟩ : Bounds).valid :=
  seed_step (s := ⟨18620, 295874032666080, 295885816595013⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start18620
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start20668 : (⟨20668, 327352618698600, 327365788967309⟩ : Bounds).valid :=
  seed_step (s := ⟨19644, 311019991696260, 311032468794225⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start19644
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start21692 : (⟨21692, 344246694916740, 344260558357003⟩ : Bounds).valid :=
  seed_step (s := ⟨20668, 327352618698600, 327365788967309⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start20668
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start22716 : (⟨22716, 360738745770480, 360753302381717⟩ : Bounds).valid :=
  seed_step (s := ⟨21692, 344246694916740, 344260558357003⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start21692
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start23740 : (⟨23740, 376982649933780, 376997899715633⟩ : Bounds).valid :=
  seed_step (s := ⟨22716, 360738745770480, 360753302381717⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start22716
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start24764 : (⟨24764, 393294482520720, 393310425473287⟩ : Bounds).valid :=
  seed_step (s := ⟨23740, 376982649933780, 376997899715633⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start23740
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start25788 : (⟨25788, 409352623239780, 409369259362695⟩ : Bounds).valid :=
  seed_step (s := ⟨24764, 393294482520720, 393310425473287⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start24764
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start26812 : (⟨26812, 425961815966940, 425979145260998⟩ : Bounds).valid :=
  seed_step (s := ⟨25788, 409352623239780, 409369259362695⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start25788
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start27836 : (⟨27836, 442306919618520, 442324942083340⟩ : Bounds).valid :=
  seed_step (s := ⟨26812, 425961815966940, 425979145260998⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start26812
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start28860 : (⟨28860, 459040185690900, 459058901327042⟩ : Bounds).valid :=
  seed_step (s := ⟨27836, 442306919618520, 442324942083340⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start27836
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start29884 : (⟨29884, 474841861953360, 474861270759480⟩ : Bounds).valid :=
  seed_step (s := ⟨28860, 459040185690900, 459058901327042⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start28860
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start30908 : (⟨30908, 490366972491000, 490387074466699⟩ : Bounds).valid :=
  seed_step (s := ⟨29884, 474841861953360, 474861270759480⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start29884
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start31932 : (⟨31932, 506104879212900, 506125674358485⟩ : Bounds).valid :=
  seed_step (s := ⟨30908, 490366972491000, 490387074466699⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start30908
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start32956 : (⟨32956, 523388504146200, 523409992463901⟩ : Bounds).valid :=
  seed_step (s := ⟨31932, 506104879212900, 506125674358485⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start31932
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start33980 : (⟨33980, 541057518911580, 541079700401953⟩ : Bounds).valid :=
  seed_step (s := ⟨32956, 523388504146200, 523409992463901⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start32956
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start35004 : (⟨35004, 556938907099740, 556961781760206⟩ : Bounds).valid :=
  seed_step (s := ⟨33980, 541057518911580, 541079700401953⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start33980
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start36028 : (⟨36028, 573032398324980, 573055966155845⟩ : Bounds).valid :=
  seed_step (s := ⟨35004, 556938907099740, 556961781760206⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start35004
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start37052 : (⟨37052, 590011038499080, 590035299501621⟩ : Bounds).valid :=
  seed_step (s := ⟨36028, 573032398324980, 573055966155845⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start36028
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start38076 : (⟨38076, 605684482533240, 605709436705574⟩ : Bounds).valid :=
  seed_step (s := ⟨37052, 590011038499080, 590035299501621⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start37052
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start39100 : (⟨39100, 621398822251020, 621424469593206⟩ : Bounds).valid :=
  seed_step (s := ⟨38076, 605684482533240, 605709436705574⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start38076
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start40124 : (⟨40124, 638167438829580, 638193779343139⟩ : Bounds).valid :=
  seed_step (s := ⟨39100, 621398822251020, 621424469593206⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start39100
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start41148 : (⟨41148, 653619075766140, 653646109449172⟩ : Bounds).valid :=
  seed_step (s := ⟨40124, 638167438829580, 638193779343139⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start40124
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start42172 : (⟨42172, 670978253742060, 671005980597317⟩ : Bounds).valid :=
  seed_step (s := ⟨41148, 653619075766140, 653646109449172⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start41148
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start43196 : (⟨43196, 688546762166340, 688575182194124⟩ : Bounds).valid :=
  seed_step (s := ⟨42172, 670978253742060, 671005980597317⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start42172
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start44220 : (⟨44220, 704276351122080, 704305464319738⟩ : Bounds).valid :=
  seed_step (s := ⟨43196, 688546762166340, 688575182194124⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start43196
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start45244 : (⟨45244, 719867310641820, 719897117009152⟩ : Bounds).valid :=
  seed_step (s := ⟨44220, 704276351122080, 704305464319738⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start44220
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start46268 : (⟨46268, 735490848079020, 735521347616073⟩ : Bounds).valid :=
  seed_step (s := ⟨45244, 719867310641820, 719897117009152⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start45244
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start47292 : (⟨47292, 751146270286500, 751177462993320⟩ : Bounds).valid :=
  seed_step (s := ⟨46268, 735490848079020, 735521347616073⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start46268
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start48316 : (⟨48316, 767867752856820, 767899638734945⟩ : Bounds).valid :=
  seed_step (s := ⟨47292, 751146270286500, 751177462993320⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start47292
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start49340 : (⟨49340, 784795793286780, 784828372336508⟩ : Bounds).valid :=
  seed_step (s := ⟨48316, 767867752856820, 767899638734945⟩) (len := 1024) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start48316
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem start50000 : (⟨50000, 795694839545100, 795728111757733⟩ : Bounds).valid :=
  seed_step (s := ⟨49340, 784795793286780, 784828372336508⟩) (len := 660) wheel2236 (by decide) (by decide) (by decide) (by decide +kernel) start49340
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt0 : weightBound 0 = 0 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt1 : weightBound 1 = 0 := weight_tick wt0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt2 : weightBound 2 = 0 := weight_tick wt1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt3 : weightBound 3 = 9010913354 := weight_tick wt2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt4 : weightBound 4 = 9010913354 := weight_tick wt3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt5 : weightBound 5 = 15595811574 := weight_tick wt4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt6 : weightBound 6 = 15595811574 := weight_tick wt5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt7 : weightBound 7 = 20794415432 := weight_tick wt6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt8 : weightBound 8 = 20794415432 := weight_tick wt7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt9 : weightBound 9 = 26686166471 := weight_tick wt8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt10 : weightBound 10 = 26686166471 := weight_tick wt9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt11 : weightBound 11 = 30567790685 := weight_tick wt10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt12 : weightBound 12 = 30567790685 := weight_tick wt11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt13 : weightBound 13 = 34033526591 := weight_tick wt12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt14 : weightBound 14 = 34033526591 := weight_tick wt13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt15 : weightBound 15 = 39492060642 := weight_tick wt14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt16 : weightBound 16 = 39492060642 := weight_tick wt15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt17 : weightBound 17 = 42351292764 := weight_tick wt16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt18 : weightBound 18 = 42351292764 := weight_tick wt17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt19 : weightBound 19 = 44969848782 := weight_tick wt18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt20 : weightBound 20 = 44969848782 := weight_tick wt19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt21 : weightBound 21 = 49070969603 := weight_tick wt20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt22 : weightBound 22 = 49070969603 := weight_tick wt21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt23 : weightBound 23 = 51370957977 := weight_tick wt22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt24 : weightBound 24 = 51370957977 := weight_tick wt23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt25 : weightBound 25 = 53970259906 := weight_tick wt24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt26 : weightBound 26 = 53970259906 := weight_tick wt25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt27 : weightBound 27 = 56935389514 := weight_tick wt26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt28 : weightBound 28 = 56935389514 := weight_tick wt27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt29 : weightBound 29 = 58866299519 := weight_tick wt28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt30 : weightBound 30 = 58866299519 := weight_tick wt29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt31 : weightBound 31 = 60714692002 := weight_tick wt30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt32 : weightBound 32 = 60714692002 := weight_tick wt31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt33 : weightBound 33 = 63521938086 := weight_tick wt32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt34 : weightBound 34 = 63521938086 := weight_tick wt33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt35 : weightBound 35 = 65919072087 := weight_tick wt34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt36 : weightBound 36 = 65919072087 := weight_tick wt35 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt37 : weightBound 37 = 67536415510 := weight_tick wt36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt38 : weightBound 38 = 67536415510 := weight_tick wt37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt39 : weightBound 39 = 69991311777 := weight_tick wt38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt40 : weightBound 40 = 69991311777 := weight_tick wt39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt41 : weightBound 41 = 71481578217 := weight_tick wt40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt42 : weightBound 42 = 71481578217 := weight_tick wt41 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt43 : weightBound 43 = 72917383092 := weight_tick wt42 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt44 : weightBound 44 = 72917383092 := weight_tick wt43 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt45 : weightBound 45 = 75458922756 := weight_tick wt44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt46 : weightBound 46 = 75458922756 := weight_tick wt45 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt47 : weightBound 47 = 76800011868 := weight_tick wt46 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt48 : weightBound 48 = 76800011868 := weight_tick wt47 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt49 : weightBound 49 = 78285327256 := weight_tick wt48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt50 : weightBound 50 = 78285327256 := weight_tick wt49 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt51 : weightBound 51 = 80256464552 := weight_tick wt50 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt52 : weightBound 52 = 80256464552 := weight_tick wt51 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt53 : weightBound 53 = 81482801873 := weight_tick wt52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt54 : weightBound 54 = 81482801873 := weight_tick wt53 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt55 : weightBound 55 = 83094369069 := weight_tick wt54 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt56 : weightBound 56 = 83094369069 := weight_tick wt55 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt57 : weightBound 57 = 84904253375 := weight_tick wt56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt58 : weightBound 58 = 84904253375 := weight_tick wt57 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt59 : weightBound 59 = 86039580655 := weight_tick wt58 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt60 : weightBound 60 = 86039580655 := weight_tick wt59 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt61 : weightBound 61 = 87137063692 := weight_tick wt60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt62 : weightBound 62 = 87137063692 := weight_tick wt61 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt63 : weightBound 63 = 88985456175 := weight_tick wt62 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt64 : weightBound 64 = 88985456175 := weight_tick wt63 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt65 : weightBound 65 = 90386191104 := weight_tick wt64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt66 : weightBound 66 = 90386191104 := weight_tick wt65 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt67 : weightBound 67 = 91415409646 := weight_tick wt66 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt68 : weightBound 68 = 91415409646 := weight_tick wt67 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt69 : weightBound 69 = 92959237459 := weight_tick wt68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt70 : weightBound 70 = 92959237459 := weight_tick wt69 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt71 : weightBound 71 = 93939545615 := weight_tick wt70 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt72 : weightBound 72 = 93939545615 := weight_tick wt71 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt73 : weightBound 73 = 94902250034 := weight_tick wt72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt74 : weightBound 74 = 94902250034 := weight_tick wt73 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt75 : weightBound 75 = 96635117987 := weight_tick wt74 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt76 : weightBound 76 = 96635117987 := weight_tick wt75 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt77 : weightBound 77 = 97801915742 := weight_tick wt76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt78 : weightBound 78 = 97801915742 := weight_tick wt77 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt79 : weightBound 79 = 98699452477 := weight_tick wt78 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt80 : weightBound 80 = 98699452477 := weight_tick wt79 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt81 : weightBound 81 = 100008730486 := weight_tick wt80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt82 : weightBound 82 = 100008730486 := weight_tick wt81 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt83 : weightBound 83 = 100879390970 := weight_tick wt82 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt84 : weightBound 84 = 100879390970 := weight_tick wt83 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt85 : weightBound 85 = 101994924715 := weight_tick wt84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt86 : weightBound 86 = 101994924715 := weight_tick wt85 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt87 : weightBound 87 = 103282198052 := weight_tick wt86 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt88 : weightBound 88 = 103282198052 := weight_tick wt87 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt89 : weightBound 89 = 104101371994 := weight_tick wt88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt90 : weightBound 90 = 104101371994 := weight_tick wt89 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt91 : weightBound 91 = 105112211633 := weight_tick wt90 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt92 : weightBound 92 = 105112211633 := weight_tick wt91 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt93 : weightBound 93 = 106325219200 := weight_tick wt92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt94 : weightBound 94 = 106325219200 := weight_tick wt93 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt95 : weightBound 95 = 107345685884 := weight_tick wt94 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt96 : weightBound 96 = 107345685884 := weight_tick wt95 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt97 : weightBound 97 = 108111035897 := weight_tick wt96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt98 : weightBound 98 = 108111035897 := weight_tick wt97 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt99 : weightBound 99 = 109347148370 := weight_tick wt98 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt100 : weightBound 100 = 109347148370 := weight_tick wt99 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt101 : weightBound 101 = 110088815854 := weight_tick wt100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt102 : weightBound 102 = 110088815854 := weight_tick wt101 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt103 : weightBound 103 = 110815940838 := weight_tick wt102 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt104 : weightBound 104 = 110815940838 := weight_tick wt103 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt105 : weightBound 105 = 112375521996 := weight_tick wt104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt106 : weightBound 106 = 112375521996 := weight_tick wt105 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt107 : weightBound 107 = 113081747426 := weight_tick wt106 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt108 : weightBound 108 = 113081747426 := weight_tick wt107 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt109 : weightBound 109 = 113781312637 := weight_tick wt108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt110 : weightBound 110 = 113781312637 := weight_tick wt109 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt111 : weightBound 111 = 114830660453 := weight_tick wt110 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt112 : weightBound 112 = 114830660453 := weight_tick wt111 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt113 : weightBound 113 = 115511430006 := weight_tick wt112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt114 : weightBound 114 = 115511430006 := weight_tick wt113 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt115 : weightBound 115 = 116377863983 := weight_tick wt114 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt116 : weightBound 116 = 116377863983 := weight_tick wt115 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt117 : weightBound 117 = 117436838843 := weight_tick wt116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt118 : weightBound 118 = 117436838843 := weight_tick wt117 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt119 : weightBound 119 = 118238290272 := weight_tick wt118 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt120 : weightBound 120 = 118238290272 := weight_tick wt119 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt121 : weightBound 121 = 118937738792 := weight_tick wt120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt122 : weightBound 122 = 118937738792 := weight_tick wt121 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt123 : weightBound 123 = 119908144846 := weight_tick wt122 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt124 : weightBound 124 = 119908144846 := weight_tick wt123 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt125 : weightBound 125 = 120684469689 := weight_tick wt124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt126 : weightBound 126 = 120684469689 := weight_tick wt125 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt127 : weightBound 127 = 121300600517 := weight_tick wt126 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt128 : weightBound 128 = 121300600517 := weight_tick wt127 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt129 : weightBound 129 = 122233048511 := weight_tick wt128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt130 : weightBound 130 = 122233048511 := weight_tick wt129 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt131 : weightBound 131 = 122835553369 := weight_tick wt130 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt132 : weightBound 132 = 122835553369 := weight_tick wt131 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt133 : weightBound 133 = 123560790698 := weight_tick wt132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt134 : weightBound 134 = 123560790698 := weight_tick wt133 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt135 : weightBound 135 = 124658273735 := weight_tick wt134 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt136 : weightBound 136 = 124658273735 := weight_tick wt135 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt137 : weightBound 137 = 125239294167 := weight_tick wt136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt138 : weightBound 138 = 125239294167 := weight_tick wt137 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt139 : weightBound 139 = 125811894013 := weight_tick wt138 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt140 : weightBound 140 = 125811894013 := weight_tick wt139 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt141 : weightBound 141 = 126678327990 := weight_tick wt140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt142 : weightBound 142 = 126678327990 := weight_tick wt141 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt143 : weightBound 143 = 127342594039 := weight_tick wt142 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt144 : weightBound 144 = 127342594039 := weight_tick wt143 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt145 : weightBound 145 = 128054307663 := weight_tick wt144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt146 : weightBound 146 = 128054307663 := weight_tick wt145 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt147 : weightBound 147 = 129011510913 := weight_tick wt146 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt148 : weightBound 148 = 129011510913 := weight_tick wt147 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt149 : weightBound 149 = 129554788434 := weight_tick wt148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt150 : weightBound 150 = 129554788434 := weight_tick wt149 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt151 : weightBound 151 = 130090822254 := weight_tick wt150 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt152 : weightBound 152 = 130090822254 := weight_tick wt151 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt153 : weightBound 153 = 130935595381 := weight_tick wt152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt154 : weightBound 154 = 130935595381 := weight_tick wt153 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt155 : weightBound 155 = 131611413883 := weight_tick wt154 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt156 : weightBound 156 = 131611413883 := weight_tick wt155 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt157 : weightBound 157 = 132131274269 := weight_tick wt156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt158 : weightBound 158 = 132131274269 := weight_tick wt157 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt159 : weightBound 159 = 132917729725 := weight_tick wt158 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt160 : weightBound 160 = 132917729725 := weight_tick wt159 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt161 : weightBound 161 = 133537361296 := weight_tick wt160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt162 : weightBound 162 = 133537361296 := weight_tick wt161 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt163 : weightBound 163 = 134042246280 := weight_tick wt162 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt164 : weightBound 164 = 134042246280 := weight_tick wt163 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt165 : weightBound 165 = 135064638372 := weight_tick wt164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt166 : weightBound 166 = 135064638372 := weight_tick wt165 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt167 : weightBound 167 = 135561533038 := weight_tick wt166 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt168 : weightBound 168 = 135561533038 := weight_tick wt167 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt169 : weightBound 169 = 136090279927 := weight_tick wt168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt170 : weightBound 170 = 136090279927 := weight_tick wt169 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt171 : weightBound 171 = 136854025432 := weight_tick wt170 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt172 : weightBound 172 = 136854025432 := weight_tick wt171 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt173 : weightBound 173 = 137333586564 := weight_tick wt172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt174 : weightBound 174 = 137333586564 := weight_tick wt173 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt175 : weightBound 175 = 138026733746 := weight_tick wt174 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt176 : weightBound 176 = 138026733746 := weight_tick wt175 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt177 : weightBound 177 = 138743782554 := weight_tick wt176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt178 : weightBound 178 = 138743782554 := weight_tick wt177 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt179 : weightBound 179 = 139211072789 := weight_tick wt178 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt180 : weightBound 180 = 139211072789 := weight_tick wt179 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt181 : weightBound 181 = 139673170910 := weight_tick wt180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt182 : weightBound 182 = 139673170910 := weight_tick wt181 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt183 : weightBound 183 = 140372094318 := weight_tick wt182 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt184 : weightBound 184 = 140372094318 := weight_tick wt183 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt185 : weightBound 185 = 140954530491 := weight_tick wt184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt186 : weightBound 186 = 140954530491 := weight_tick wt185 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt187 : weightBound 187 = 141478723047 := weight_tick wt186 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt188 : weightBound 188 = 141478723047 := weight_tick wt187 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt189 : weightBound 189 = 142255304611 := weight_tick wt188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt190 : weightBound 190 = 142255304611 := weight_tick wt189 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt191 : weightBound 191 = 142700378065 := weight_tick wt190 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt192 : weightBound 192 = 142700378065 := weight_tick wt191 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt193 : weightBound 193 = 143140815337 := weight_tick wt192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt194 : weightBound 194 = 143140815337 := weight_tick wt193 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt195 : weightBound 195 = 144021689880 := weight_tick wt194 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt196 : weightBound 196 = 144021689880 := weight_tick wt195 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt197 : weightBound 197 = 144453138636 := weight_tick wt196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt198 : weightBound 198 = 144453138636 := weight_tick wt197 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt199 : weightBound 199 = 144883730067 := weight_tick wt198 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt200 : weightBound 200 = 144883730067 := weight_tick wt199 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt201 : weightBound 201 = 145529617213 := weight_tick wt200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt202 : weightBound 202 = 145529617213 := weight_tick wt201 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt203 : weightBound 203 = 146037099971 := weight_tick wt202 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt204 : weightBound 204 = 146037099971 := weight_tick wt203 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt205 : weightBound 205 = 146569956867 := weight_tick wt204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt206 : weightBound 206 = 146569956867 := weight_tick wt205 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt207 : weightBound 207 = 147221095128 := weight_tick wt206 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt208 : weightBound 208 = 147221095128 := weight_tick wt207 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt209 : weightBound 209 = 147698596520 := weight_tick wt208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt210 : weightBound 210 = 147698596520 := weight_tick wt209 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt211 : weightBound 211 = 148107883427 := weight_tick wt210 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt212 : weightBound 212 = 148107883427 := weight_tick wt211 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt213 : weightBound 213 = 148721813788 := weight_tick wt212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt214 : weightBound 214 = 148721813788 := weight_tick wt213 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt215 : weightBound 215 = 149233422422 := weight_tick wt214 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt216 : weightBound 216 = 149233422422 := weight_tick wt215 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt217 : weightBound 217 = 149714774632 := weight_tick wt216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt218 : weightBound 218 = 149714774632 := weight_tick wt217 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt219 : weightBound 219 = 150316464894 := weight_tick wt218 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt220 : weightBound 220 = 150316464894 := weight_tick wt219 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt221 : weightBound 221 = 150767732590 := weight_tick wt220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt222 : weightBound 222 = 150767732590 := weight_tick wt221 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt223 : weightBound 223 = 151158018165 := weight_tick wt222 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt224 : weightBound 224 = 151158018165 := weight_tick wt223 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt225 : weightBound 225 = 151885822706 := weight_tick wt224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt226 : weightBound 226 = 151885822706 := weight_tick wt225 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt227 : weightBound 227 = 152272267595 := weight_tick wt226 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt228 : weightBound 228 = 152272267595 := weight_tick wt227 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt229 : weightBound 229 = 152655322617 := weight_tick wt228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt230 : weightBound 230 = 152655322617 := weight_tick wt229 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt231 : weightBound 231 = 153383127158 := weight_tick wt230 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt232 : weightBound 232 = 153383127158 := weight_tick wt231 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt233 : weightBound 233 = 153759577783 := weight_tick wt232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt234 : weightBound 234 = 153759577783 := weight_tick wt233 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt235 : weightBound 235 = 154238000023 := weight_tick wt234 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt236 : weightBound 236 = 154238000023 := weight_tick wt235 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt237 : weightBound 237 = 154802292921 := weight_tick wt236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt238 : weightBound 238 = 154802292921 := weight_tick wt237 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt239 : weightBound 239 = 155172165577 := weight_tick wt238 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt240 : weightBound 240 = 155172165577 := weight_tick wt239 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt241 : weightBound 241 = 155538955961 := weight_tick wt240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt242 : weightBound 242 = 155538955961 := weight_tick wt241 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt243 : weightBound 243 = 156082349122 := weight_tick wt242 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt244 : weightBound 244 = 156082349122 := weight_tick wt243 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt245 : weightBound 245 = 156606335384 := weight_tick wt244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt246 : weightBound 246 = 156606335384 := weight_tick wt245 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt247 : weightBound 247 = 157017089270 := weight_tick wt246 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt248 : weightBound 248 = 157017089270 := weight_tick wt247 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt249 : weightBound 249 = 157558082192 := weight_tick wt248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt250 : weightBound 250 = 157558082192 := weight_tick wt249 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt251 : weightBound 251 = 157912973549 := weight_tick wt250 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt252 : weightBound 252 = 157912973549 := weight_tick wt251 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt253 : weightBound 253 = 158316259182 := weight_tick wt252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt254 : weightBound 254 = 158316259182 := weight_tick wt253 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt255 : weightBound 255 = 159009406364 := weight_tick wt254 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt256 : weightBound 256 = 159009406364 := weight_tick wt255 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt257 : weightBound 257 = 159358687561 := weight_tick wt256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt258 : weightBound 258 = 159358687561 := weight_tick wt257 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt259 : weightBound 259 = 159772650461 := weight_tick wt258 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt260 : weightBound 260 = 159772650461 := weight_tick wt259 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt261 : weightBound 261 = 160304888475 := weight_tick wt260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt262 : weightBound 262 = 160304888475 := weight_tick wt261 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt263 : weightBound 263 = 160646170866 := weight_tick wt262 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt264 : weightBound 264 = 160646170866 := weight_tick wt263 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt265 : weightBound 265 = 161076055416 := weight_tick wt264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt266 : weightBound 266 = 161076055416 := weight_tick wt265 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt267 : weightBound 267 = 161584100793 := weight_tick wt266 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt268 : weightBound 268 = 161584100793 := weight_tick wt267 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt269 : weightBound 269 = 161920328904 := weight_tick wt268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt270 : weightBound 270 = 161920328904 := weight_tick wt269 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt271 : weightBound 271 = 162254066436 := weight_tick wt270 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt272 : weightBound 272 = 162254066436 := weight_tick wt271 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt273 : weightBound 273 = 162879824308 := weight_tick wt272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt274 : weightBound 274 = 162879824308 := weight_tick wt273 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt275 : weightBound 275 = 163330369976 := weight_tick wt274 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt276 : weightBound 276 = 163330369976 := weight_tick wt275 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt277 : weightBound 277 = 163656852344 := weight_tick wt276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt278 : weightBound 278 = 163656852344 := weight_tick wt277 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt279 : weightBound 279 = 164157458642 := weight_tick wt278 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt280 : weightBound 280 = 164157458642 := weight_tick wt279 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt281 : weightBound 281 = 164481752502 := weight_tick wt280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt282 : weightBound 282 = 164481752502 := weight_tick wt281 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt283 : weightBound 283 = 164803746406 := weight_tick wt282 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt284 : weightBound 284 = 164803746406 := weight_tick wt283 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt285 : weightBound 285 = 165434317800 := weight_tick wt284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt286 : weightBound 286 = 165434317800 := weight_tick wt285 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt287 : weightBound 287 = 165812660637 := weight_tick wt286 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt288 : weightBound 288 = 165812660637 := weight_tick wt287 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt289 : weightBound 289 = 166146492552 := weight_tick wt288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt290 : weightBound 290 = 166146492552 := weight_tick wt289 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt291 : weightBound 291 = 166619421098 := weight_tick wt290 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt292 : weightBound 292 = 166619421098 := weight_tick wt291 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt293 : weightBound 293 = 166932761605 := weight_tick wt292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt294 : weightBound 294 = 166932761605 := weight_tick wt293 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt295 : weightBound 295 = 167327138450 := weight_tick wt294 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt296 : weightBound 296 = 167327138450 := weight_tick wt295 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt297 : weightBound 297 = 167835446383 := weight_tick wt296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt298 : weightBound 298 = 167835446383 := weight_tick wt297 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt299 : weightBound 299 = 168182019974 := weight_tick wt298 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt300 : weightBound 300 = 168182019974 := weight_tick wt299 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt301 : weightBound 301 = 168545097069 := weight_tick wt300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt302 : weightBound 302 = 168545097069 := weight_tick wt301 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt303 : weightBound 303 = 169002574209 := weight_tick wt302 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt304 : weightBound 304 = 169002574209 := weight_tick wt303 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt305 : weightBound 305 = 169386693272 := weight_tick wt304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt306 : weightBound 306 = 169386693272 := weight_tick wt305 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt307 : weightBound 307 = 169687963126 := weight_tick wt306 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt308 : weightBound 308 = 169687963126 := weight_tick wt307 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt309 : weightBound 309 = 170139867906 := weight_tick wt308 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt310 : weightBound 310 = 170139867906 := weight_tick wt309 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt311 : weightBound 311 = 170437250407 := weight_tick wt310 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt312 : weightBound 312 = 170437250407 := weight_tick wt311 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt313 : weightBound 313 = 170732726610 := weight_tick wt312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt314 : weightBound 314 = 170732726610 := weight_tick wt313 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt315 : weightBound 315 = 171372925049 := weight_tick wt314 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt316 : weightBound 316 = 171372925049 := weight_tick wt315 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt317 : weightBound 317 = 171664661047 := weight_tick wt316 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt318 : weightBound 318 = 171664661047 := weight_tick wt317 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt319 : weightBound 319 = 171996381484 := weight_tick wt318 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt320 : weightBound 320 = 171996381484 := weight_tick wt319 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt321 : weightBound 321 = 172434502816 := weight_tick wt320 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt322 : weightBound 322 = 172434502816 := weight_tick wt321 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt323 : weightBound 323 = 172757008797 := weight_tick wt322 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt324 : weightBound 324 = 172757008797 := weight_tick wt323 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt325 : weightBound 325 = 173144015974 := weight_tick wt324 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem wt326 : weightBound 326 = 173144015974 := weight_tick wt325 (by decide +kernel)
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert50000 : Span ⟨50000, 795694839545100, 795728111757733⟩ ⟨58192, 927918209307540, 928220422817159⟩ :=
  span_trace (rows := [(50020,0),(50040,749),(50060,749),(50080,499),(50100,499),(50120,749),(50140,749),(50160,749),(50180,249),(50200,0),(50220,249),(50240,749),(50260,0),(50280,749),(50300,499),(50320,249),(50340,749),(50360,499),(50380,499),(50400,499),(50420,499),(50440,249),(50460,499),(50480,249),(50500,249),(50520,499),(50540,499),(50560,750),(50580,0),(50600,1250),(50620,0),(50640,250),(50660,500),(50680,250),(50700,250),(50720,250),(50740,250),(50760,500),(50780,750),(50800,250),(50820,0),(50840,750),(50860,500),(50880,500),(50900,500),(50920,250),(50940,500),(50960,500),(50980,500),(51000,500),(51020,250),(51040,250),(51060,750),(51080,500),(51100,0),(51120,250),(51140,750),(51160,500),(51180,250),(51200,750),(51220,500),(51240,500),(51260,500),(51280,250),(51300,500),(51320,250),(51340,250),(51360,1001),(51380,250),(51400,250),(51420,751),(51440,1252),(51460,250),(51480,751),(51500,500),(51520,751),(51540,500),(51560,250),(51580,500),(51600,751),(51620,500),(51640,500),(51660,501),(51680,501),(51700,501),(51720,501),(51740,250),(51760,250),(51780,501),(51800,501),(51820,501),(51840,751),(51860,501),(51880,501),(51900,501),(51920,501),(51940,250),(51960,501),(51980,751),(52000,250),(52020,250),(52040,501),(52060,501),(52080,501),(52100,250),(52120,250),(52140,501),(52160,501),(52180,501),(52200,752),(52220,250),(52240,501),(52260,752),(52280,250),(52300,501),(52320,501),(52340,250),(52360,0),(52380,1003),(52400,501),(52420,0),(52440,250),(52460,501),(52480,0),(52500,250),(52521,752),(52542,501),(52563,752),(52584,1003),(52605,0),(52626,250),(52647,752),(52668,250),(52689,250),(52710,752),(52731,752),(52752,501),(52773,501),(52794,251),(52815,502),(52836,251),(52857,251),(52878,502),(52899,753),(52920,753),(52941,251),(52962,502),(52983,1004),(53004,502),(53025,251),(53046,0),(53067,502),(53088,753),(53109,753),(53130,753),(53151,502),(53172,502),(53193,502),(53214,502),(53235,502),(53256,251),(53277,502),(53298,502),(53319,502),(53340,502),(53361,502),(53382,502),(53403,251),(53424,753),(53445,502),(53466,251),(53487,251),(53508,502),(53529,251),(53550,251),(53571,502),(53592,251),(53613,1005),(53634,1005),(53655,502),(53676,251),(53697,502),(53718,502),(53739,502),(53760,251),(53781,502),(53802,502),(53823,502),(53844,251),(53865,754),(53886,251),(53907,1005),(53928,754),(53949,251),(53970,503),(53991,251),(54012,754),(54033,251),(54054,503),(54075,251),(54096,503),(54117,251),(54138,503),(54159,503),(54180,503),(54201,503),(54222,251),(54243,0),(54264,251),(54285,503),(54306,503),(54327,754),(54348,503),(54369,503),(54390,503),(54411,755),(54432,755),(54453,755),(54474,251),(54495,251),(54516,755),(54537,503),(54558,755),(54579,755),(54600,503),(54621,503),(54642,755),(54663,251),(54684,755),(54705,0),(54726,755),(54747,251),(54768,503),(54789,755),(54810,251),(54831,251),(54852,503),(54873,251),(54894,503),(54915,251),(54936,503),(54957,503),(54978,503),(54999,503),(55020,503),(55042,251),(55064,1007),(55086,503),(55108,251),(55130,756),(55152,252),(55174,504),(55196,0),(55218,1008),(55240,504),(55262,756),(55284,0),(55306,252),(55328,252),(55350,1260),(55372,252),(55394,504),(55416,504),(55438,0),(55460,756),(55482,252),(55504,504),(55526,252),(55548,756),(55570,0),(55592,504),(55614,504),(55636,1008),(55658,252),(55680,1008),(55702,756),(55724,756),(55746,252),(55768,252),(55790,252),(55812,756),(55834,1261),(55856,756),(55878,252),(55900,504),(55922,756),(55944,757),(55966,252),(55988,504),(56010,757),(56032,0),(56054,757),(56076,0),(56098,757),(56120,757),(56142,504),(56164,252),(56186,757),(56208,504),(56230,252),(56252,757),(56274,757),(56296,0),(56318,504),(56340,252),(56362,252),(56384,757),(56406,505),(56428,252),(56450,757),(56472,505),(56494,1010),(56516,757),(56538,1010),(56560,252),(56582,252),(56604,757),(56626,252),(56648,505),(56670,505),(56692,757),(56714,757),(56736,252),(56758,505),(56780,758),(56802,252),(56824,1010),(56846,505),(56868,252),(56890,252),(56912,1263),(56934,758),(56956,505),(56978,505),(57000,1011),(57022,0),(57044,505),(57066,505),(57088,505),(57110,758),(57132,505),(57154,758),(57176,505),(57198,758),(57220,252),(57242,758),(57264,505),(57286,758),(57308,505),(57330,252),(57352,758),(57374,505),(57396,505),(57418,505),(57440,252),(57462,252),(57484,252),(57506,758),(57529,505),(57552,0),(57575,759),(57598,506),(57621,253),(57644,506),(57667,759),(57690,506),(57713,759),(57736,759),(57759,506),(57782,506),(57805,1012),(57828,253),(57851,759),(57874,506),(57897,253),(57920,759),(57943,506),(57966,253),(57989,506),(58012,253),(58035,759),(58058,759),(58081,759),(58104,253),(58127,506),(58150,506),(58173,1012),(58192,253)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt64) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert58192 : Span ⟨58192, 927918209307540, 928220422817159⟩ ⟨66384, 1056561473885280, 1057097278180489⟩ :=
  span_trace (rows := [(58215,1013),(58238,1013),(58261,253),(58284,253),(58307,0),(58330,759),(58353,253),(58376,759),(58399,760),(58422,760),(58445,760),(58468,506),(58491,506),(58514,253),(58537,253),(58560,506),(58583,760),(58606,506),(58629,253),(58652,253),(58675,506),(58698,760),(58721,506),(58744,760),(58767,506),(58790,760),(58813,0),(58836,253),(58859,0),(58882,0),(58905,760),(58928,1014),(58951,507),(58974,507),(58997,760),(59020,507),(59043,760),(59066,760),(59089,760),(59112,507),(59135,760),(59158,507),(59181,507),(59204,507),(59227,1014),(59250,761),(59273,507),(59296,253),(59319,0),(59342,507),(59365,761),(59388,761),(59411,761),(59434,507),(59457,1014),(59480,761),(59503,253),(59526,507),(59549,253),(59572,761),(59595,253),(59618,507),(59641,761),(59664,761),(59687,507),(59710,761),(59733,507),(59756,761),(59779,507),(59802,507),(59825,253),(59848,253),(59871,253),(59894,507),(59917,0),(59940,507),(59963,507),(59986,507),(60009,253),(60033,761),(60057,507),(60081,253),(60105,1269),(60129,508),(60153,762),(60177,762),(60201,0),(60225,762),(60249,0),(60273,1016),(60297,508),(60321,254),(60345,762),(60369,254),(60393,508),(60417,508),(60441,254),(60465,762),(60489,0),(60513,762),(60537,508),(60561,254),(60585,0),(60609,762),(60633,1016),(60657,762),(60681,762),(60705,508),(60729,508),(60753,508),(60777,1017),(60801,508),(60825,508),(60849,0),(60873,508),(60897,508),(60921,1271),(60945,762),(60969,508),(60993,0),(61017,508),(61041,508),(61065,763),(61089,0),(61113,508),(61137,508),(61161,763),(61185,254),(61209,0),(61233,763),(61257,254),(61281,254),(61305,763),(61329,0),(61353,1017),(61377,508),(61401,508),(61425,763),(61449,254),(61473,763),(61497,763),(61521,763),(61545,254),(61569,1018),(61593,254),(61617,763),(61641,763),(61665,763),(61689,1018),(61713,254),(61737,763),(61761,509),(61785,254),(61809,0),(61833,509),(61857,509),(61881,764),(61905,0),(61929,509),(61953,509),(61977,509),(62001,1018),(62025,764),(62049,509),(62073,764),(62097,254),(62121,509),(62145,1273),(62169,0),(62193,764),(62217,764),(62241,509),(62265,0),(62289,254),(62313,1019),(62337,509),(62361,509),(62385,254),(62409,254),(62433,509),(62457,0),(62481,1019),(62505,764),(62530,254),(62555,764),(62580,254),(62605,1019),(62630,509),(62655,764),(62680,254),(62705,764),(62730,254),(62755,764),(62780,510),(62805,510),(62830,510),(62855,255),(62880,765),(62905,510),(62930,765),(62955,255),(62980,510),(63005,1020),(63030,255),(63055,255),(63080,1020),(63105,510),(63130,510),(63155,510),(63180,255),(63205,510),(63230,255),(63255,510),(63280,255),(63305,510),(63330,765),(63355,1020),(63380,765),(63405,765),(63430,765),(63455,510),(63480,765),(63505,765),(63530,510),(63555,510),(63580,510),(63605,1021),(63630,1021),(63655,510),(63680,765),(63705,1021),(63730,766),(63755,510),(63780,510),(63805,1021),(63830,510),(63855,766),(63880,510),(63905,255),(63930,766),(63955,255),(63980,255),(64005,255),(64030,766),(64055,510),(64080,510),(64105,510),(64130,510),(64155,511),(64180,511),(64205,511),(64230,511),(64255,511),(64280,511),(64305,766),(64330,511),(64355,255),(64380,255),(64405,766),(64430,0),(64455,1022),(64480,0),(64505,766),(64530,255),(64555,255),(64580,766),(64605,511),(64630,1022),(64655,255),(64680,1022),(64705,255),(64730,511),(64755,255),(64780,255),(64805,767),(64830,511),(64855,511),(64880,767),(64905,511),(64930,767),(64955,511),(64980,255),(65005,511),(65031,767),(65057,511),(65083,511),(65109,767),(65135,1023),(65161,511),(65187,1279),(65213,511),(65239,255),(65265,255),(65291,767),(65317,511),(65343,511),(65369,511),(65395,767),(65421,767),(65447,767),(65473,255),(65499,511),(65525,511),(65551,1024),(65577,512),(65603,1024),(65629,768),(65655,768),(65681,512),(65707,1024),(65733,1280),(65759,0),(65785,512),(65811,512),(65837,768),(65863,768),(65889,512),(65915,256),(65941,768),(65967,768),(65993,768),(66019,0),(66045,768),(66071,768),(66097,512),(66123,768),(66149,256),(66175,768),(66201,512),(66227,256),(66253,256),(66279,256),(66305,512),(66331,0),(66357,768),(66383,1281),(66384,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt66) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert66384 : Span ⟨66384, 1056561473885280, 1057097278180489⟩ ⟨74576, 1187734032522840, 1188475701720048⟩ :=
  span_trace (rows := [(66410,256),(66436,512),(66462,512),(66488,512),(66514,769),(66540,769),(66566,512),(66592,769),(66618,769),(66644,512),(66670,256),(66696,256),(66722,1025),(66748,512),(66774,769),(66800,512),(66826,512),(66852,512),(66878,769),(66904,512),(66930,512),(66956,1025),(66982,769),(67008,256),(67034,513),(67060,769),(67086,769),(67112,256),(67138,513),(67164,1026),(67190,1026),(67216,513),(67242,769),(67268,513),(67294,769),(67320,256),(67346,513),(67372,513),(67398,256),(67424,1026),(67450,1026),(67476,256),(67502,1283),(67529,513),(67556,770),(67583,1026),(67610,770),(67637,513),(67664,256),(67691,256),(67718,513),(67745,770),(67772,1027),(67799,770),(67826,770),(67853,770),(67880,256),(67907,770),(67934,770),(67961,1027),(67988,770),(68015,256),(68042,513),(68069,513),(68096,513),(68123,770),(68150,513),(68177,513),(68204,0),(68231,1284),(68258,256),(68285,770),(68312,256),(68339,256),(68366,256),(68393,513),(68420,256),(68447,771),(68474,514),(68501,1285),(68528,514),(68555,771),(68582,514),(68609,257),(68636,514),(68663,514),(68690,771),(68717,771),(68744,771),(68771,771),(68798,514),(68825,771),(68852,0),(68879,514),(68906,1285),(68933,771),(68960,257),(68987,257),(69014,771),(69041,771),(69068,514),(69095,257),(69122,514),(69149,771),(69176,514),(69203,1029),(69230,257),(69257,1029),(69284,514),(69311,0),(69338,771),(69365,257),(69392,1029),(69419,514),(69446,771),(69473,1029),(69500,1286),(69527,0),(69554,257),(69581,257),(69608,257),(69635,257),(69662,514),(69689,257),(69716,772),(69743,514),(69770,772),(69797,257),(69824,514),(69851,1029),(69878,772),(69905,257),(69932,772),(69959,515),(69986,0),(70013,1287),(70041,515),(70069,772),(70097,257),(70125,1287),(70153,515),(70181,1030),(70209,1030),(70237,772),(70265,515),(70293,515),(70321,1030),(70349,257),(70377,515),(70405,772),(70433,515),(70461,1030),(70489,773),(70517,515),(70545,515),(70573,773),(70601,515),(70629,1030),(70657,515),(70685,515),(70713,515),(70741,515),(70769,515),(70797,515),(70825,257),(70853,1031),(70881,773),(70909,515),(70937,1031),(70965,773),(70993,1031),(71021,773),(71049,515),(71077,515),(71105,515),(71133,515),(71161,1031),(71189,515),(71217,515),(71245,515),(71273,1031),(71301,515),(71329,773),(71357,1289),(71385,515),(71413,1289),(71441,773),(71469,515),(71497,1032),(71525,258),(71553,1032),(71581,516),(71609,516),(71637,258),(71665,516),(71693,516),(71721,1290),(71749,258),(71777,516),(71805,258),(71833,774),(71861,1032),(71889,1032),(71917,774),(71945,516),(71973,774),(72001,1032),(72029,258),(72057,1032),(72085,516),(72113,1291),(72141,258),(72169,774),(72197,258),(72225,774),(72253,1032),(72281,774),(72309,516),(72337,516),(72365,516),(72393,774),(72421,258),(72449,258),(72477,774),(72505,1033),(72534,258),(72563,775),(72592,258),(72621,516),(72650,1033),(72679,1033),(72708,775),(72737,775),(72766,516),(72795,258),(72824,775),(72853,0),(72882,775),(72911,1550),(72940,775),(72969,775),(72998,775),(73027,775),(73056,775),(73085,775),(73114,258),(73143,1034),(73172,0),(73201,517),(73230,0),(73259,775),(73288,258),(73317,775),(73346,517),(73375,1034),(73404,517),(73433,775),(73462,517),(73491,775),(73520,258),(73549,775),(73578,775),(73607,1034),(73636,517),(73665,776),(73694,1034),(73723,776),(73752,517),(73781,517),(73810,258),(73839,517),(73868,1035),(73897,776),(73926,258),(73955,776),(73984,517),(74013,258),(74042,776),(74071,776),(74100,776),(74129,258),(74158,776),(74187,1035),(74216,1294),(74245,517),(74274,258),(74303,1035),(74332,776),(74361,517),(74390,1035),(74419,776),(74448,258),(74477,776),(74506,258),(74535,1294),(74564,517),(74576,517)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt68) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert74576 : Span ⟨74576, 1187734032522840, 1188475701720048⟩ ⟨82768, 1319859668532900, 1320785021923690⟩ :=
  span_trace (rows := [(74605,517),(74634,776),(74663,259),(74692,259),(74721,1295),(74750,777),(74779,1036),(74808,259),(74837,777),(74866,777),(74895,1036),(74924,777),(74953,777),(74982,259),(75011,259),(75041,1295),(75071,0),(75101,518),(75131,259),(75161,777),(75191,777),(75221,1036),(75251,777),(75281,777),(75311,518),(75341,777),(75371,777),(75401,1036),(75431,777),(75461,259),(75491,259),(75521,777),(75551,1037),(75581,1037),(75611,518),(75641,1037),(75671,518),(75701,777),(75731,1296),(75761,259),(75791,1037),(75821,778),(75851,259),(75881,518),(75911,259),(75941,1037),(75971,259),(76001,1556),(76031,518),(76061,259),(76091,778),(76121,518),(76151,778),(76181,778),(76211,259),(76241,518),(76271,1297),(76301,519),(76331,259),(76361,519),(76391,1038),(76421,519),(76451,519),(76481,778),(76511,1038),(76541,778),(76571,519),(76601,519),(76631,778),(76661,519),(76691,778),(76721,519),(76751,259),(76781,1298),(76811,259),(76841,1038),(76871,519),(76901,519),(76931,779),(76961,779),(76991,519),(77021,519),(77051,1038),(77081,519),(77111,519),(77141,519),(77171,779),(77201,519),(77231,259),(77261,1298),(77291,1299),(77321,259),(77351,1039),(77381,779),(77411,259),(77441,779),(77471,519),(77501,1039),(77532,1039),(77563,1299),(77594,1039),(77625,779),(77656,519),(77687,779),(77718,1039),(77749,1299),(77780,519),(77811,779),(77842,519),(77873,779),(77904,519),(77935,519),(77966,260),(77997,780),(78028,780),(78059,1040),(78090,260),(78121,520),(78152,520),(78183,1300),(78214,780),(78245,780),(78276,260),(78307,1040),(78338,520),(78369,780),(78400,0),(78431,520),(78462,520),(78493,780),(78524,1040),(78555,780),(78586,1040),(78617,520),(78648,520),(78679,520),(78710,780),(78741,780),(78772,0),(78803,1561),(78834,520),(78865,780),(78896,1041),(78927,520),(78958,520),(78989,780),(79020,0),(79051,780),(79082,260),(79113,781),(79144,520),(79175,1041),(79206,1041),(79237,520),(79268,520),(79299,781),(79330,781),(79361,1041),(79392,520),(79423,1302),(79454,781),(79485,260),(79516,260),(79547,520),(79578,781),(79609,1041),(79640,1302),(79671,521),(79702,1302),(79733,0),(79764,260),(79795,521),(79826,1302),(79857,1042),(79888,781),(79919,1042),(79950,521),(79981,781),(80012,781),(80044,521),(80076,521),(80108,521),(80140,260),(80172,1303),(80204,781),(80236,1303),(80268,782),(80300,782),(80332,782),(80364,782),(80396,521),(80428,260),(80460,782),(80492,1042),(80524,260),(80556,521),(80588,521),(80620,782),(80652,1043),(80684,1564),(80716,782),(80748,521),(80780,1043),(80812,1043),(80844,782),(80876,521),(80908,260),(80940,1565),(80972,521),(81004,521),(81036,1304),(81068,1043),(81100,1043),(81132,782),(81164,521),(81196,521),(81228,1043),(81260,521),(81292,521),(81324,782),(81356,1043),(81388,782),(81420,522),(81452,522),(81484,522),(81516,261),(81548,1044),(81580,1305),(81612,261),(81644,783),(81676,1044),(81708,1305),(81740,522),(81772,783),(81804,522),(81836,261),(81868,783),(81900,783),(81932,1044),(81964,783),(81996,783),(82028,1305),(82060,1044),(82092,522),(82124,0),(82156,1044),(82188,783),(82220,1306),(82252,1044),(82284,783),(82316,522),(82348,261),(82380,1045),(82412,522),(82444,261),(82476,1045),(82508,1306),(82541,522),(82574,1306),(82607,522),(82640,1045),(82673,522),(82706,261),(82739,1045),(82768,784)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt71) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert82768 : Span ⟨82768, 1319859668532900, 1320785021923690⟩ ⟨90960, 1448782964571360, 1449874673471587⟩ :=
  span_trace (rows := [(82801,1045),(82834,522),(82867,522),(82900,784),(82933,522),(82966,522),(82999,522),(83032,784),(83065,784),(83098,1045),(83131,522),(83164,261),(83197,261),(83230,1307),(83263,1046),(83296,784),(83329,523),(83362,784),(83395,523),(83428,1307),(83461,1307),(83494,523),(83527,261),(83560,523),(83593,1046),(83626,1046),(83659,784),(83692,523),(83725,784),(83758,261),(83791,1046),(83824,261),(83857,785),(83890,523),(83923,1046),(83956,523),(83989,785),(84022,523),(84055,523),(84088,785),(84121,523),(84154,1047),(84187,785),(84220,785),(84253,1308),(84286,261),(84319,1309),(84352,523),(84385,261),(84418,1047),(84451,1309),(84484,1047),(84517,785),(84550,785),(84583,523),(84616,261),(84649,785),(84682,785),(84715,1047),(84748,785),(84781,523),(84814,1047),(84847,261),(84880,1047),(84913,261),(84946,261),(84979,1309),(85012,524),(85046,786),(85080,524),(85114,1572),(85148,786),(85182,262),(85216,1048),(85250,1310),(85284,262),(85318,786),(85352,524),(85386,1048),(85420,262),(85454,1572),(85488,524),(85522,524),(85556,786),(85590,524),(85624,1310),(85658,786),(85692,1048),(85726,786),(85760,524),(85794,524),(85828,524),(85862,1573),(85896,262),(85930,524),(85964,524),(85998,262),(86032,1311),(86066,0),(86100,786),(86134,1049),(86168,786),(86202,1311),(86236,262),(86270,1574),(86304,1049),(86338,524),(86372,1574),(86406,787),(86440,524),(86474,1049),(86508,787),(86542,1049),(86576,524),(86610,787),(86644,524),(86678,262),(86712,787),(86746,787),(86780,787),(86814,524),(86848,524),(86882,1050),(86916,0),(86950,1050),(86984,1050),(87018,787),(87052,787),(87086,525),(87120,787),(87154,1050),(87188,787),(87222,525),(87256,787),(87290,787),(87324,1313),(87358,262),(87392,525),(87426,787),(87460,787),(87494,788),(87528,1050),(87563,1576),(87598,788),(87633,1050),(87668,788),(87703,1576),(87738,525),(87773,1050),(87808,788),(87843,525),(87878,788),(87913,788),(87948,788),(87983,1051),(88018,1051),(88053,525),(88088,525),(88123,525),(88158,262),(88193,525),(88228,525),(88263,1051),(88298,262),(88333,788),(88368,525),(88403,525),(88438,788),(88473,788),(88508,525),(88543,525),(88578,262),(88613,1051),(88648,262),(88683,1577),(88718,0),(88753,1051),(88788,263),(88823,2367),(88858,526),(88893,1052),(88928,789),(88963,526),(88998,789),(89033,1052),(89068,789),(89103,1315),(89138,1315),(89173,263),(89208,526),(89243,1315),(89278,789),(89313,526),(89348,526),(89383,789),(89418,1315),(89453,789),(89488,526),(89523,1315),(89558,526),(89593,1052),(89628,1316),(89663,1052),(89698,1052),(89733,0),(89768,789),(89803,789),(89838,1053),(89873,789),(89908,789),(89943,1053),(89978,789),(90013,1316),(90049,1053),(90085,1316),(90121,790),(90157,526),(90193,1053),(90229,1316),(90265,790),(90301,790),(90337,263),(90373,1053),(90409,1317),(90445,526),(90481,790),(90517,526),(90553,1317),(90589,263),(90625,790),(90661,1053),(90697,790),(90733,790),(90769,263),(90805,790),(90841,1054),(90877,527),(90913,1054),(90949,790),(90960,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt75) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert90960 : Span ⟨90960, 1448782964571360, 1449874673471587⟩ ⟨99152, 1581294683560680, 1582538191884720⟩ :=
  span_trace (rows := [(90996,790),(91032,790),(91068,263),(91104,1054),(91140,1054),(91176,1318),(91212,790),(91248,790),(91284,790),(91320,1054),(91356,263),(91392,1318),(91428,1054),(91464,1318),(91500,527),(91536,527),(91572,527),(91608,1054),(91644,791),(91680,263),(91716,791),(91752,263),(91788,1055),(91824,1318),(91860,527),(91896,527),(91932,527),(91968,1582),(92004,791),(92040,527),(92076,527),(92112,1055),(92148,527),(92184,1055),(92220,791),(92256,1583),(92292,263),(92328,791),(92364,1319),(92400,1583),(92436,1055),(92472,791),(92508,1055),(92545,0),(92582,1319),(92619,263),(92656,1319),(92693,1583),(92730,1056),(92767,1056),(92804,1056),(92841,792),(92878,1320),(92915,528),(92952,1056),(92989,792),(93026,528),(93063,792),(93100,1056),(93137,1056),(93174,792),(93211,792),(93248,792),(93285,1584),(93322,792),(93359,792),(93396,792),(93433,792),(93470,264),(93507,1849),(93544,528),(93581,1321),(93618,528),(93655,528),(93692,264),(93729,792),(93766,792),(93803,264),(93840,792),(93877,528),(93914,1585),(93951,1057),(93988,1057),(94025,792),(94062,793),(94099,793),(94136,1057),(94173,793),(94210,528),(94247,528),(94284,793),(94321,1057),(94358,1322),(94395,264),(94432,1057),(94469,1322),(94506,528),(94543,1322),(94580,1057),(94617,1057),(94654,793),(94691,264),(94728,1058),(94765,264),(94802,1322),(94839,1058),(94876,1058),(94913,793),(94950,529),(94987,529),(95024,1322),(95062,264),(95100,1587),(95138,1058),(95176,529),(95214,1323),(95252,1058),(95290,1587),(95328,793),(95366,264),(95404,1058),(95442,1058),(95480,1323),(95518,529),(95556,1058),(95594,794),(95632,1323),(95670,529),(95708,529),(95746,1323),(95784,794),(95822,1588),(95860,264),(95898,1059),(95936,1059),(95974,1059),(96012,794),(96050,794),(96088,794),(96126,264),(96164,794),(96202,1059),(96240,1059),(96278,794),(96316,794),(96354,1324),(96392,264),(96430,529),(96468,1324),(96506,1324),(96544,529),(96582,794),(96620,794),(96658,264),(96696,794),(96734,794),(96772,1589),(96810,1060),(96848,1060),(96886,530),(96924,795),(96962,795),(97000,1060),(97038,1060),(97076,530),(97114,530),(97152,795),(97190,1590),(97228,265),(97266,795),(97304,795),(97342,265),(97380,1060),(97418,795),(97456,1060),(97494,530),(97532,1060),(97571,1325),(97610,1325),(97649,530),(97688,795),(97727,265),(97766,265),(97805,1060),(97844,1060),(97883,1856),(97922,265),(97961,1061),(98000,795),(98039,795),(98078,795),(98117,530),(98156,795),(98195,265),(98234,1061),(98273,796),(98312,530),(98351,1326),(98390,1061),(98429,1061),(98468,1061),(98507,1061),(98546,796),(98585,796),(98624,530),(98663,1061),(98702,530),(98741,1592),(98780,530),(98819,796),(98858,530),(98897,1592),(98936,1327),(98975,1062),(99014,1062),(99053,1062),(99092,796),(99131,1062),(99152,1062)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt76) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert99152 : Span ⟨99152, 1581294683560680, 1582538191884720⟩ ⟨107344, 1711264631840940, 1712648156083049⟩ :=
  span_trace (rows := [(99191,796),(99230,265),(99269,1327),(99308,531),(99347,531),(99386,1062),(99425,1062),(99464,531),(99503,796),(99542,796),(99581,1593),(99620,531),(99659,531),(99698,1062),(99737,1594),(99776,531),(99815,797),(99854,1328),(99893,1062),(99932,1062),(99971,531),(100010,797),(100050,797),(100090,531),(100130,797),(100170,797),(100210,1063),(100250,531),(100290,797),(100330,797),(100370,1329),(100410,1063),(100450,797),(100490,797),(100530,1595),(100570,1063),(100610,531),(100650,797),(100690,531),(100730,797),(100770,1063),(100810,797),(100850,1063),(100890,265),(100930,797),(100970,1063),(101010,1063),(101050,531),(101090,1064),(101130,1330),(101170,1064),(101210,1596),(101250,266),(101290,1330),(101330,532),(101370,1330),(101410,798),(101450,1064),(101490,1064),(101530,1064),(101570,1064),(101610,1064),(101650,798),(101690,798),(101730,1064),(101770,1064),(101810,1064),(101850,798),(101890,1064),(101930,1064),(101970,798),(102010,1064),(102050,1331),(102090,1331),(102130,1064),(102170,798),(102210,1331),(102250,1065),(102290,798),(102330,1331),(102370,798),(102410,798),(102450,532),(102490,798),(102530,1065),(102571,1598),(102612,1065),(102653,799),(102694,1065),(102735,266),(102776,799),(102817,799),(102858,532),(102899,1065),(102940,1065),(102981,532),(103022,799),(103063,532),(103104,1865),(103145,532),(103186,799),(103227,266),(103268,532),(103309,799),(103350,799),(103391,799),(103432,1332),(103473,799),(103514,533),(103555,799),(103596,1599),(103637,533),(103678,1066),(103719,1066),(103760,266),(103801,799),(103842,1066),(103883,533),(103924,1066),(103965,533),(104006,2133),(104047,1066),(104088,800),(104129,1333),(104170,800),(104211,1066),(104252,1066),(104293,533),(104334,1333),(104375,533),(104416,1066),(104457,266),(104498,1333),(104539,800),(104580,1333),(104621,533),(104662,1067),(104703,1334),(104744,1600),(104785,1067),(104826,800),(104867,1067),(104908,800),(104949,1067),(104990,1067),(105031,1067),(105073,533),(105115,533),(105157,533),(105199,800),(105241,1067),(105283,1334),(105325,533),(105367,1601),(105409,1601),(105451,533),(105493,533),(105535,1868),(105577,801),(105619,1068),(105661,534),(105703,1335),(105745,534),(105787,1068),(105829,534),(105871,534),(105913,1068),(105955,801),(105997,1335),(106039,1068),(106081,0),(106123,1335),(106165,534),(106207,1068),(106249,1068),(106291,1335),(106333,1603),(106375,1335),(106417,1068),(106459,1335),(106501,534),(106543,1068),(106585,0),(106627,1068),(106669,1603),(106711,1068),(106753,1603),(106795,1069),(106837,534),(106879,1603),(106921,801),(106963,1336),(107005,534),(107047,534),(107089,1603),(107131,1069),(107173,534),(107215,1069),(107257,802),(107299,802),(107341,802),(107344,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt79) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert107344 : Span ⟨107344, 1711264631840940, 1712648156083049⟩ ⟨115536, 1839494780699400, 1841007230502172⟩ :=
  span_trace (rows := [(107386,1069),(107428,0),(107470,1069),(107512,802),(107555,0),(107598,534),(107641,1337),(107684,534),(107727,1604),(107770,802),(107813,802),(107856,1069),(107899,1337),(107942,1070),(107985,802),(108028,1337),(108071,802),(108114,1070),(108157,802),(108200,1337),(108243,1337),(108286,802),(108329,1070),(108372,802),(108415,1070),(108458,802),(108501,1070),(108544,1338),(108587,1070),(108630,0),(108673,1070),(108716,803),(108759,803),(108802,1338),(108845,803),(108888,1606),(108931,1338),(108974,1874),(109017,803),(109060,535),(109103,1071),(109146,1338),(109189,1071),(109232,1071),(109275,535),(109318,1071),(109361,803),(109404,1606),(109447,803),(109490,1339),(109533,803),(109576,1071),(109619,1607),(109662,803),(109705,535),(109748,803),(109791,535),(109834,1339),(109877,1607),(109920,1607),(109963,803),(110006,267),(110050,803),(110094,1339),(110138,535),(110182,267),(110226,535),(110270,1340),(110314,1072),(110358,804),(110402,268),(110446,1072),(110490,804),(110534,1340),(110578,1608),(110622,1340),(110666,1340),(110710,268),(110754,1340),(110798,536),(110842,1072),(110886,1072),(110930,1608),(110974,1340),(111018,536),(111062,1340),(111106,536),(111150,1609),(111194,536),(111238,1072),(111282,1072),(111326,804),(111370,804),(111414,536),(111458,1073),(111502,1341),(111546,1073),(111590,536),(111634,1073),(111678,1341),(111722,536),(111766,804),(111810,1609),(111854,1341),(111898,1341),(111942,536),(111986,1341),(112030,536),(112074,1073),(112118,1073),(112162,1073),(112206,805),(112250,1878),(112294,1342),(112338,1342),(112382,1073),(112426,536),(112470,536),(112514,805),(112559,536),(112604,1879),(112649,537),(112694,1074),(112739,0),(112784,1074),(112829,805),(112874,805),(112919,1342),(112964,1074),(113009,805),(113054,2148),(113099,1342),(113144,1343),(113189,2686),(113234,1074),(113279,268),(113324,268),(113369,1611),(113414,805),(113459,805),(113504,1074),(113549,806),(113594,806),(113639,537),(113684,806),(113729,806),(113774,1074),(113819,1612),(113864,537),(113909,1075),(113954,806),(113999,1343),(114044,1343),(114089,1343),(114134,268),(114179,1075),(114224,1612),(114269,806),(114314,1075),(114359,806),(114404,537),(114449,537),(114494,1613),(114539,0),(114584,1075),(114629,1344),(114674,1613),(114719,1075),(114764,1075),(114809,1613),(114854,806),(114899,806),(114944,806),(114989,537),(115034,1344),(115080,1075),(115126,807),(115172,1345),(115218,807),(115264,1076),(115310,1076),(115356,1614),(115402,807),(115448,538),(115494,807),(115536,807)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt80) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert115536 : Span ⟨115536, 1839494780699400, 1841007230502172⟩ ⟨123728, 1972629639003540, 1974262696607879⟩ :=
  span_trace (rows := [(115582,1076),(115628,1345),(115674,1076),(115720,538),(115766,1614),(115812,2153),(115858,1345),(115904,2422),(115950,538),(115996,1076),(116042,807),(116088,269),(116134,1615),(116180,1076),(116226,807),(116272,1076),(116318,807),(116364,1076),(116410,807),(116456,1346),(116502,1077),(116548,1346),(116594,807),(116640,269),(116686,807),(116732,1346),(116778,538),(116824,1346),(116870,1077),(116916,808),(116962,1616),(117008,1077),(117054,1616),(117100,269),(117146,1347),(117192,808),(117238,1077),(117284,1616),(117330,808),(117376,1347),(117422,538),(117468,1077),(117514,1077),(117561,1077),(117608,808),(117655,808),(117702,1347),(117749,1347),(117796,1617),(117843,1617),(117890,1347),(117937,1078),(117984,1078),(118031,539),(118078,1617),(118125,539),(118172,1348),(118219,1078),(118266,1078),(118313,808),(118360,269),(118407,1348),(118454,1348),(118501,1078),(118548,539),(118595,1078),(118642,1078),(118689,1348),(118736,809),(118783,1078),(118830,1078),(118877,1078),(118924,1618),(118971,809),(119018,269),(119065,1348),(119112,1888),(119159,809),(119206,1079),(119253,1079),(119300,1349),(119347,539),(119394,809),(119441,809),(119488,269),(119535,1079),(119582,1349),(119629,1079),(119676,1349),(119723,1619),(119770,809),(119817,1619),(119864,1349),(119911,809),(119958,1079),(120005,1349),(120053,1349),(120101,1349),(120149,539),(120197,1349),(120245,1080),(120293,1080),(120341,810),(120389,810),(120437,1620),(120485,270),(120533,540),(120581,1620),(120629,1080),(120677,1350),(120725,1350),(120773,1350),(120821,810),(120869,1620),(120917,1620),(120965,1620),(121013,1350),(121061,1080),(121109,810),(121157,1080),(121205,1080),(121253,270),(121301,1351),(121349,1891),(121397,1351),(121445,1080),(121493,1351),(121541,1081),(121589,1621),(121637,1891),(121685,270),(121733,1351),(121781,270),(121829,540),(121877,810),(121925,1081),(121973,1622),(122021,1081),(122069,2162),(122117,811),(122165,811),(122213,1622),(122261,811),(122309,1351),(122357,1081),(122405,1622),(122453,811),(122501,1352),(122550,1081),(122599,1352),(122648,540),(122697,1081),(122746,1081),(122795,1081),(122844,1082),(122893,1623),(122942,811),(122991,1082),(123040,1082),(123089,1082),(123138,1082),(123187,541),(123236,1352),(123285,811),(123334,1082),(123383,1082),(123432,1353),(123481,1353),(123530,1623),(123579,811),(123628,1353),(123677,1623),(123726,811),(123728,270)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt82) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert123728 : Span ⟨123728, 1972629639003540, 1974262696607879⟩ ⟨131920, 2102947547168160, 2104692894803830⟩ :=
  span_trace (rows := [(123777,1082),(123826,1353),(123875,1082),(123924,812),(123973,1082),(124022,1624),(124071,270),(124120,541),(124169,1624),(124218,1624),(124267,812),(124316,1624),(124365,1624),(124414,270),(124463,1354),(124512,1083),(124561,1354),(124610,812),(124659,541),(124708,1625),(124757,1083),(124806,2166),(124855,1083),(124904,270),(124953,1083),(125002,1083),(125052,812),(125102,1083),(125152,1896),(125202,812),(125252,1354),(125302,1083),(125352,1083),(125402,1354),(125452,1083),(125502,812),(125552,1355),(125602,542),(125652,1626),(125702,1355),(125752,1626),(125802,1084),(125852,813),(125902,1084),(125952,1355),(126002,813),(126052,2168),(126102,813),(126152,1355),(126202,542),(126252,1626),(126302,542),(126352,1898),(126402,542),(126452,813),(126502,2169),(126552,1084),(126602,542),(126652,1084),(126702,813),(126752,1898),(126802,813),(126852,1084),(126902,542),(126952,1085),(127002,813),(127052,1085),(127102,542),(127152,1085),(127202,813),(127252,1627),(127302,1899),(127352,813),(127402,814),(127452,814),(127502,1085),(127553,1085),(127604,1356),(127655,1356),(127706,1899),(127757,1899),(127808,814),(127859,1628),(127910,814),(127961,1085),(128012,814),(128063,1085),(128114,814),(128165,1085),(128216,1357),(128267,1085),(128318,1086),(128369,1629),(128420,1629),(128471,1357),(128522,1900),(128573,814),(128624,1086),(128675,1357),(128726,1086),(128777,1086),(128828,543),(128879,1901),(128930,543),(128981,1901),(129032,1629),(129083,1086),(129134,1629),(129185,271),(129236,1901),(129287,1086),(129338,815),(129389,1086),(129440,1086),(129491,1630),(129542,2173),(129593,1358),(129644,1358),(129695,271),(129746,1087),(129797,1358),(129848,543),(129899,815),(129950,1087),(130001,1087),(130053,1359),(130105,1630),(130157,815),(130209,1087),(130261,1631),(130313,1087),(130365,1087),(130417,1631),(130469,1359),(130521,1359),(130573,1087),(130625,1087),(130677,1903),(130729,1359),(130781,271),(130833,1631),(130885,1087),(130937,271),(130989,1359),(131041,1087),(131093,815),(131145,1360),(131197,544),(131249,1360),(131301,1088),(131353,1088),(131405,1088),(131457,1632),(131509,1632),(131561,816),(131613,816),(131665,1088),(131717,1632),(131769,1088),(131821,1360),(131873,1088),(131920,1088)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt85) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert131920 : Span ⟨131920, 2102947547168160, 2104692894803830⟩ ⟨140112, 2234526290053200, 2236377689397391⟩ :=
  span_trace (rows := [(131972,1905),(132024,544),(132076,1088),(132128,816),(132180,1360),(132232,544),(132284,1633),(132336,1361),(132388,1361),(132440,1361),(132492,544),(132544,1905),(132597,544),(132650,1905),(132703,1633),(132756,1633),(132809,816),(132862,1361),(132915,1089),(132968,1633),(133021,817),(133074,1361),(133127,1634),(133180,817),(133233,1089),(133286,1906),(133339,1361),(133392,1362),(133445,817),(133498,1089),(133551,1089),(133604,1089),(133657,1089),(133710,1362),(133763,1089),(133816,1362),(133869,817),(133922,817),(133975,817),(134028,1090),(134081,1907),(134134,1090),(134187,1090),(134240,1362),(134293,1907),(134346,1090),(134399,1635),(134452,1090),(134505,817),(134558,545),(134611,1635),(134664,272),(134717,1635),(134770,817),(134823,817),(134876,1635),(134929,1363),(134982,545),(135035,1636),(135089,1363),(135143,818),(135197,1363),(135251,1090),(135305,1636),(135359,1363),(135413,1363),(135467,1909),(135521,1091),(135575,818),(135629,2455),(135683,1363),(135737,1636),(135791,1091),(135845,818),(135899,1364),(135953,1091),(136007,545),(136061,1364),(136115,1364),(136169,818),(136223,1637),(136277,1364),(136331,1091),(136385,1910),(136439,1910),(136493,1637),(136547,2183),(136601,818),(136655,1364),(136709,1091),(136763,1637),(136817,1091),(136871,1091),(136925,1092),(136979,1638),(137033,1365),(137087,546),(137141,1092),(137195,1638),(137249,1365),(137303,1092),(137357,1092),(137411,1911),(137465,1365),(137519,1365),(137574,819),(137629,1092),(137684,1092),(137739,1365),(137794,1092),(137849,1092),(137904,819),(137959,1912),(138014,1092),(138069,819),(138124,1639),(138179,1366),(138234,1092),(138289,1639),(138344,1092),(138399,1093),(138454,1912),(138509,1093),(138564,1366),(138619,1913),(138674,1366),(138729,819),(138784,819),(138839,1366),(138894,1640),(138949,1093),(139004,820),(139059,546),(139114,1093),(139169,1093),(139224,1093),(139279,820),(139334,1913),(139389,1640),(139444,1640),(139499,1367),(139554,1093),(139609,1367),(139664,1093),(139719,1093),(139774,1640),(139829,820),(139884,1367),(139939,1367),(139994,1641),(140049,547),(140105,1094),(140112,273)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt85) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert140112 : Span ⟨140112, 2234526290053200, 2236377689397391⟩ ⟨148304, 2364096292410600, 2366047505135785⟩ :=
  span_trace (rows := [(140168,1094),(140224,1641),(140280,1367),(140336,1367),(140392,1094),(140448,1915),(140504,1094),(140560,1641),(140616,1094),(140672,1641),(140728,1368),(140784,1915),(140840,1641),(140896,1368),(140952,1094),(141008,821),(141064,821),(141120,1368),(141176,1094),(141232,1642),(141288,1916),(141344,1094),(141400,1094),(141456,1095),(141512,1642),(141568,821),(141624,1368),(141680,2190),(141736,1642),(141792,1095),(141848,1369),(141904,1095),(141960,1643),(142016,1095),(142072,1916),(142128,1095),(142184,1369),(142240,1917),(142296,273),(142352,821),(142408,1369),(142464,1095),(142520,547),(142577,2191),(142634,1643),(142691,547),(142748,1095),(142805,1643),(142862,821),(142919,1643),(142976,1370),(143033,822),(143090,548),(143147,1644),(143204,822),(143261,1370),(143318,1096),(143375,822),(143432,1096),(143489,1644),(143546,1918),(143603,1370),(143660,1370),(143717,1370),(143774,822),(143831,2193),(143888,1096),(143945,274),(144002,1645),(144059,822),(144116,1096),(144173,1645),(144230,548),(144287,1371),(144344,1645),(144401,822),(144458,1645),(144515,1371),(144572,1097),(144629,1645),(144686,822),(144743,1371),(144800,1645),(144857,1097),(144914,1097),(144971,1371),(145028,1371),(145086,1371),(145144,1371),(145202,548),(145260,1371),(145318,1371),(145376,548),(145434,1646),(145492,1920),(145550,2195),(145608,1097),(145666,1097),(145724,1921),(145782,1372),(145840,1372),(145898,823),(145956,1097),(146014,1921),(146072,1921),(146130,1098),(146188,823),(146246,1647),(146304,1372),(146362,1372),(146420,1647),(146478,1098),(146536,1098),(146594,1098),(146652,1372),(146710,1372),(146768,1098),(146826,1098),(146884,1373),(146942,1647),(147000,1373),(147058,1098),(147116,1373),(147174,1098),(147232,1922),(147290,1098),(147348,1922),(147406,1373),(147464,1373),(147522,1098),(147581,1373),(147640,1373),(147699,1373),(147758,1373),(147817,2198),(147876,1099),(147935,549),(147994,824),(148053,824),(148112,1374),(148171,1923),(148230,1374),(148289,824),(148304,549)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt88) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span000 : Span ⟨50000, 795694839545100, 795728111757733⟩ ⟨148304, 2364096292410600, 2366047505135785⟩ :=
  (span_trans (span_trans (span_trans cert50000 (span_trans cert58192 cert66384)) (span_trans cert74576 (span_trans cert82768 cert90960))) (span_trans (span_trans cert99152 (span_trans cert107344 cert115536)) (span_trans cert123728 (span_trans cert131920 cert140112))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert148304 : Span ⟨148304, 2364096292410600, 2366047505135785⟩ ⟨156496, 2496941415193500, 2498986896126956⟩ :=
  span_trace (rows := [(148363,824),(148422,1649),(148481,1374),(148540,1649),(148599,824),(148658,1099),(148717,1649),(148776,1374),(148835,1374),(148894,1649),(148953,1649),(149012,1374),(149071,1924),(149130,1924),(149189,1649),(149248,824),(149307,1650),(149366,1375),(149425,2475),(149484,550),(149543,2475),(149602,1100),(149661,1100),(149720,1100),(149779,1650),(149838,1100),(149897,1375),(149956,1650),(150015,1375),(150075,1100),(150135,1925),(150195,825),(150255,2476),(150315,825),(150375,1100),(150435,2201),(150495,550),(150555,1651),(150615,1926),(150675,825),(150735,825),(150795,1376),(150855,1100),(150915,1926),(150975,1376),(151035,1926),(151095,1101),(151155,825),(151215,1927),(151275,1651),(151335,825),(151395,1927),(151455,1376),(151515,1376),(151575,2202),(151635,1652),(151695,2202),(151755,1101),(151815,1652),(151875,1376),(151935,1377),(151995,1101),(152055,1652),(152115,1652),(152175,550),(152235,1928),(152295,1377),(152355,550),(152415,1652),(152475,2203),(152535,1101),(152596,826),(152657,2204),(152718,826),(152779,1377),(152840,2204),(152901,1653),(152962,1653),(153023,1102),(153084,1377),(153145,1377),(153206,551),(153267,551),(153328,1929),(153389,1653),(153450,1929),(153511,1653),(153572,1653),(153633,1102),(153694,827),(153755,1654),(153816,551),(153877,1102),(153938,1378),(153999,1654),(154060,1102),(154121,2205),(154182,1378),(154243,1378),(154304,1654),(154365,1378),(154426,1654),(154487,827),(154548,1103),(154609,1379),(154670,1654),(154731,1379),(154792,1655),(154853,1379),(154914,1379),(154975,1103),(155036,1655),(155098,1379),(155160,827),(155222,2207),(155284,827),(155346,1655),(155408,1655),(155470,1379),(155532,1103),(155594,1931),(155656,1379),(155718,2207),(155780,1931),(155842,1655),(155904,1931),(155966,276),(156028,828),(156090,1380),(156152,1656),(156214,276),(156276,2208),(156338,828),(156400,1104),(156462,828),(156496,1104)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt90) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert156496 : Span ⟨156496, 2496941415193500, 2498986896126956⟩ ⟨164688, 2627307150513540, 2629442047621423⟩ :=
  span_trace (rows := [(156558,828),(156620,1380),(156682,1932),(156744,1932),(156806,1104),(156868,1104),(156930,1104),(156992,1380),(157054,1657),(157116,1380),(157178,1380),(157240,2209),(157302,2485),(157364,1933),(157426,552),(157488,1657),(157550,1381),(157613,1104),(157676,1657),(157739,1105),(157802,1381),(157865,1381),(157928,1657),(157991,1105),(158054,1657),(158117,828),(158180,1105),(158243,1934),(158306,1105),(158369,1658),(158432,1381),(158495,829),(158558,1381),(158621,2487),(158684,1105),(158747,829),(158810,1934),(158873,1105),(158936,1105),(158999,1105),(159062,1105),(159125,1382),(159188,1382),(159251,1935),(159314,829),(159377,1382),(159440,1659),(159503,1935),(159566,1382),(159629,1659),(159692,1382),(159755,1659),(159818,2489),(159881,1659),(159944,1106),(160007,829),(160071,1383),(160135,1936),(160199,1383),(160263,1659),(160327,829),(160391,1383),(160455,1659),(160519,1106),(160583,1106),(160647,1936),(160711,2490),(160775,1383),(160839,1660),(160903,1660),(160967,830),(161031,1383),(161095,2214),(161159,1383),(161223,830),(161287,1383),(161351,1660),(161415,1384),(161479,1107),(161543,1660),(161607,1660),(161671,1384),(161735,1107),(161799,2214),(161863,830),(161927,1938),(161991,1661),(162055,1384),(162119,1384),(162183,276),(162247,830),(162311,2215),(162375,553),(162439,1384),(162503,1384),(162568,1938),(162633,1661),(162698,1661),(162763,2215),(162828,1385),(162893,1939),(162958,1385),(163023,1939),(163088,831),(163153,1662),(163218,1662),(163283,1108),(163348,1385),(163413,1939),(163478,1108),(163543,1385),(163608,1108),(163673,2216),(163738,1108),(163803,1385),(163868,1940),(163933,1385),(163998,1940),(164063,1385),(164128,1385),(164193,1385),(164258,1940),(164323,1663),(164388,1663),(164453,1940),(164518,1108),(164583,831),(164648,1663),(164688,1109)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt93) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert164688 : Span ⟨164688, 2627307150513540, 2629442047621423⟩ ⟨172880, 2756684457954900, 2758904612352698⟩ :=
  span_trace (rows := [(164753,1109),(164818,1109),(164883,1386),(164948,554),(165013,1386),(165079,1663),(165145,1109),(165211,1386),(165277,832),(165343,1941),(165409,1664),(165475,1664),(165541,1664),(165607,1941),(165673,1387),(165739,1941),(165805,832),(165871,1387),(165937,1387),(166003,1109),(166069,1664),(166135,554),(166201,1664),(166267,1387),(166333,1664),(166399,1665),(166465,1387),(166531,555),(166597,1387),(166663,2497),(166729,1665),(166795,1110),(166861,2498),(166927,1110),(166993,1665),(167059,2220),(167125,2498),(167191,1388),(167257,1110),(167323,1665),(167389,1110),(167455,2498),(167521,1110),(167588,555),(167655,2221),(167722,1110),(167789,1666),(167856,555),(167923,2499),(167990,833),(168057,1388),(168124,1388),(168191,833),(168258,1666),(168325,1666),(168392,1111),(168459,1388),(168526,1388),(168593,1111),(168660,1666),(168727,1389),(168794,1666),(168861,555),(168928,1944),(168995,1111),(169062,1389),(169129,2223),(169196,1111),(169263,1945),(169330,1667),(169397,1389),(169464,1111),(169531,1945),(169598,1111),(169665,1945),(169732,1389),(169799,1945),(169866,1667),(169933,1667),(170000,1667),(170068,1668),(170136,1390),(170204,1390),(170272,2502),(170340,1112),(170408,2780),(170476,1112),(170544,1668),(170612,1390),(170680,1390),(170748,1390),(170816,2502),(170884,1946),(170952,1112),(171020,1112),(171088,2225),(171156,834),(171224,1668),(171292,1390),(171360,1390),(171428,1112),(171496,1947),(171564,1669),(171632,1112),(171700,2225),(171768,1947),(171836,1669),(171904,1669),(171972,1391),(172040,1391),(172108,1391),(172176,1669),(172244,1948),(172312,1391),(172380,1948),(172448,2226),(172516,556),(172585,1948),(172654,2226),(172723,2226),(172792,1113),(172861,1670),(172880,835)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt92) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert172880 : Span ⟨172880, 2756684457954900, 2758904612352698⟩ ⟨181072, 2886955925258460, 2889257178064377⟩ :=
  span_trace (rows := [(172949,556),(173018,1670),(173087,1948),(173156,1113),(173225,1949),(173294,1670),(173363,1392),(173432,556),(173501,1392),(173570,1392),(173639,1113),(173708,2506),(173777,1671),(173846,1671),(173915,1671),(173984,1671),(174053,1671),(174122,2228),(174191,1392),(174260,1392),(174329,1671),(174398,1392),(174467,1671),(174536,1671),(174605,1114),(174674,2228),(174743,1114),(174812,1671),(174881,1393),(174950,1950),(175019,1393),(175089,1672),(175159,836),(175229,557),(175299,1114),(175369,1672),(175439,1393),(175509,1672),(175579,1114),(175649,1393),(175719,1672),(175789,1951),(175859,1672),(175929,1393),(175999,2230),(176069,2230),(176139,1394),(176209,1951),(176279,1673),(176349,2230),(176419,2509),(176489,1394),(176559,2788),(176629,1952),(176699,1115),(176769,1394),(176839,2231),(176909,1394),(176979,1673),(177049,1952),(177119,1115),(177189,1115),(177259,1673),(177329,1394),(177399,1115),(177469,1673),(177539,1952),(177610,837),(177681,1116),(177752,837),(177823,1953),(177894,1674),(177965,1953),(178036,1116),(178107,1953),(178178,1395),(178249,1953),(178320,1395),(178391,1395),(178462,1953),(178533,1953),(178604,2233),(178675,1674),(178746,1116),(178817,2233),(178888,1675),(178959,2791),(179030,1116),(179101,1954),(179172,1675),(179243,1675),(179314,1116),(179385,2233),(179456,1954),(179527,1954),(179598,2234),(179669,1675),(179740,1954),(179811,1396),(179882,1675),(179953,2793),(180024,2234),(180096,1396),(180168,838),(180240,1676),(180312,2514),(180384,1955),(180456,1117),(180528,1676),(180600,1676),(180672,1397),(180744,838),(180816,2235),(180888,838),(180960,838),(181032,1117),(181072,838)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt95) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert181072 : Span ⟨181072, 2886955925258460, 2889257178064377⟩ ⟨189264, 3019268711007120, 3021647596488196⟩ :=
  span_trace (rows := [(181144,1117),(181216,1956),(181288,1676),(181360,838),(181432,1677),(181504,1397),(181576,1397),(181648,1397),(181720,1397),(181792,2795),(181864,559),(181936,2516),(182008,1397),(182080,2236),(182152,2516),(182224,1677),(182296,1398),(182368,1677),(182440,1398),(182512,2237),(182585,1398),(182658,2796),(182731,1677),(182804,1398),(182877,1678),(182950,1957),(183023,1678),(183096,1957),(183169,839),(183242,559),(183315,2237),(183388,2517),(183461,1678),(183534,2797),(183607,1678),(183680,839),(183753,1678),(183826,1399),(183899,1119),(183972,1958),(184045,2238),(184118,1679),(184191,1679),(184264,1399),(184337,2238),(184410,839),(184483,1399),(184556,1679),(184629,1959),(184702,1959),(184775,1679),(184848,1679),(184921,1399),(184994,1399),(185067,1959),(185141,2239),(185215,1959),(185289,1119),(185363,2239),(185437,1120),(185511,1400),(185585,2800),(185659,1400),(185733,2240),(185807,1960),(185881,2240),(185955,1960),(186029,2520),(186103,1680),(186177,1960),(186251,1960),(186325,2240),(186399,1400),(186473,1120),(186547,560),(186621,1961),(186695,1961),(186769,2521),(186843,1120),(186917,1961),(186991,560),(187065,1401),(187139,3082),(187213,2241),(187287,1681),(187361,1401),(187435,2522),(187509,1681),(187584,1401),(187659,1681),(187734,1681),(187809,1121),(187884,1681),(187959,1962),(188034,1962),(188109,280),(188184,1682),(188259,841),(188334,2803),(188409,1682),(188484,1962),(188559,1121),(188634,1682),(188709,1962),(188784,1682),(188859,1962),(188934,1963),(189009,1682),(189084,1963),(189159,1121),(189234,1402),(189264,1121)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt97) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert189264 : Span ⟨189264, 3019268711007120, 3021647596488196⟩ ⟨197456, 3150692188923840, 3153145241342887⟩ :=
  span_trace (rows := [(189339,1121),(189414,2524),(189489,2244),(189564,2244),(189639,1683),(189714,2244),(189789,1122),(189864,1963),(189939,1683),(190014,2244),(190090,1122),(190166,1683),(190242,561),(190318,2244),(190394,2244),(190470,561),(190546,1683),(190622,1964),(190698,1683),(190774,2245),(190850,2526),(190926,1964),(191002,561),(191078,1964),(191154,1964),(191230,1122),(191306,1965),(191382,842),(191458,1403),(191534,3088),(191610,1684),(191686,1684),(191762,1965),(191838,2527),(191914,1123),(191990,1123),(192066,2246),(192142,1684),(192218,1684),(192294,1965),(192370,1965),(192446,1685),(192522,1123),(192599,2527),(192676,2247),(192753,1404),(192830,1966),(192907,2247),(192984,2247),(193061,2247),(193138,842),(193215,2247),(193292,1123),(193369,1404),(193446,2247),(193523,1966),(193600,1685),(193677,1686),(193754,1686),(193831,2248),(193908,2529),(193985,1686),(194062,1405),(194139,2248),(194216,1686),(194293,1124),(194370,843),(194447,1405),(194524,1405),(194601,1405),(194678,1405),(194755,2530),(194832,1686),(194909,1968),(194986,1686),(195063,1968),(195141,2249),(195219,1687),(195297,1968),(195375,1968),(195453,1687),(195531,1968),(195609,1406),(195687,562),(195765,2812),(195843,1406),(195921,2250),(195999,2250),(196077,1687),(196155,1406),(196233,2250),(196311,1969),(196389,1125),(196467,1125),(196545,1969),(196623,1688),(196701,1969),(196779,1969),(196857,1406),(196935,1969),(197013,1407),(197091,1969),(197169,1969),(197247,1407),(197325,2532),(197403,2533),(197456,1125)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert197456 : Span ⟨197456, 3150692188923840, 3153145241342887⟩ ⟨205648, 3280025828092860, 3282550274858139⟩ :=
  span_trace (rows := [(197534,844),(197613,2251),(197692,1970),(197771,1970),(197850,1688),(197929,1689),(198008,1970),(198087,1970),(198166,1407),(198245,1970),(198324,2252),(198403,1689),(198482,2534),(198561,1407),(198640,1971),(198719,1971),(198798,844),(198877,2816),(198956,1971),(199035,1971),(199114,1689),(199193,1126),(199272,1408),(199351,1408),(199430,2253),(199509,2253),(199588,1126),(199667,1408),(199746,2535),(199825,2535),(199904,1408),(199983,1690),(200062,2254),(200142,1127),(200222,1972),(200302,1972),(200382,2254),(200462,1690),(200542,845),(200622,1972),(200702,1409),(200782,1409),(200862,1409),(200942,2536),(201022,1691),(201102,1409),(201182,1973),(201262,1973),(201342,1409),(201422,1409),(201502,2255),(201582,1691),(201662,1973),(201742,1691),(201822,2819),(201902,2255),(201982,2819),(202062,1691),(202142,2255),(202222,1128),(202302,1410),(202382,1974),(202462,1410),(202542,1410),(202623,1692),(202704,1974),(202785,2256),(202866,1410),(202947,1974),(203028,2538),(203109,846),(203190,1128),(203271,1974),(203352,2821),(203433,2821),(203514,846),(203595,1692),(203676,2257),(203757,282),(203838,2257),(203919,1975),(204000,2257),(204081,1975),(204162,1975),(204243,846),(204324,1411),(204405,2540),(204486,1975),(204567,1975),(204648,1975),(204729,1129),(204810,2258),(204891,1411),(204972,1411),(205053,1976),(205135,2258),(205217,2258),(205299,1411),(205381,1411),(205463,3106),(205545,2259),(205627,2259),(205648,282)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt98) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert205648 : Span ⟨205648, 3280025828092860, 3282550274858139⟩ ⟨213840, 3412129976540340, 3414723045067124⟩ :=
  span_trace (rows := [(205730,1694),(205812,847),(205894,1694),(205976,1977),(206058,2824),(206140,1412),(206222,2542),(206304,3107),(206386,1412),(206468,2259),(206550,1977),(206632,1695),(206714,1130),(206796,847),(206878,1695),(206960,3107),(207042,1695),(207124,1412),(207206,1977),(207288,1695),(207370,2260),(207452,1695),(207534,3391),(207617,1978),(207700,2260),(207783,1695),(207866,1695),(207949,1695),(208032,2261),(208115,1978),(208198,1696),(208281,2544),(208364,1696),(208447,2261),(208530,3392),(208613,1413),(208696,1696),(208779,1696),(208862,1413),(208945,1979),(209028,1696),(209111,1413),(209194,1696),(209277,3110),(209360,2545),(209443,1696),(209526,1696),(209609,2545),(209692,1979),(209775,1979),(209858,2545),(209941,1697),(210024,2263),(210108,1697),(210192,3111),(210276,2263),(210360,2263),(210444,1980),(210528,2263),(210612,1131),(210696,1414),(210780,1980),(210864,2263),(210948,2263),(211032,848),(211116,2546),(211200,1981),(211284,2547),(211368,1981),(211452,1698),(211536,1698),(211620,1981),(211704,2264),(211788,1981),(211872,1698),(211956,2830),(212040,1415),(212124,1415),(212208,1981),(212292,1415),(212376,1132),(212460,1982),(212544,1415),(212629,1982),(212714,1982),(212799,566),(212884,2548),(212969,1699),(213054,1982),(213139,2265),(213224,2265),(213309,2265),(213394,2265),(213479,1416),(213564,1982),(213649,2266),(213734,1133),(213819,1133),(213840,849)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt100) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert213840 : Span ⟨213840, 3412129976540340, 3414723045067124⟩ ⟨222032, 3543276195585060, 3545935113283243⟩ :=
  span_trace (rows := [(213925,1699),(214010,3116),(214095,2549),(214180,1699),(214265,1983),(214350,850),(214435,1983),(214520,3117),(214605,1700),(214690,2267),(214775,2267),(214860,2550),(214945,1700),(215030,850),(215116,1133),(215202,2550),(215288,1417),(215374,1984),(215460,2267),(215546,2267),(215632,1133),(215718,1700),(215804,1984),(215890,1701),(215976,2268),(216062,1417),(216148,2268),(216234,1984),(216320,1417),(216406,1984),(216492,1134),(216578,2268),(216664,1985),(216750,1418),(216836,2552),(216922,2552),(217008,1701),(217094,1418),(217180,1701),(217266,2269),(217352,2553),(217438,2836),(217524,1985),(217611,1418),(217698,2269),(217785,1986),(217872,1418),(217959,1418),(218046,1418),(218133,2837),(218220,1702),(218307,1418),(218394,1418),(218481,2837),(218568,1986),(218655,2554),(218742,2270),(218829,1702),(218916,1986),(219003,2838),(219090,2270),(219177,1987),(219264,1135),(219351,1703),(219438,2555),(219525,1987),(219612,1987),(219699,2555),(219786,2555),(219873,2839),(219960,2839),(220047,2271),(220135,851),(220223,2271),(220311,1419),(220399,2555),(220487,1704),(220575,2272),(220663,1136),(220751,2272),(220839,1988),(220927,3408),(221015,1136),(221103,2840),(221191,852),(221279,2840),(221367,1420),(221455,1988),(221543,2272),(221631,1988),(221719,2557),(221807,1988),(221895,1704),(221983,1420),(222032,1989)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt102) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert222032 : Span ⟨222032, 3543276195585060, 3545935113283243⟩ ⟨230224, 3676596124186260, 3679318811617435⟩ :=
  span_trace (rows := [(222120,2273),(222208,2557),(222296,1136),(222384,2841),(222472,1421),(222560,1989),(222649,1705),(222738,1421),(222827,1989),(222916,1989),(223005,2558),(223094,2558),(223183,1421),(223272,2842),(223361,3127),(223450,1990),(223539,1705),(223628,1705),(223717,1990),(223806,1421),(223895,1990),(223984,1706),(224073,2559),(224162,1706),(224251,2559),(224340,2275),(224429,1706),(224518,2275),(224607,1706),(224696,1991),(224785,2275),(224874,1422),(224963,2560),(225052,1422),(225142,2275),(225232,2844),(225322,1991),(225412,2276),(225502,1991),(225592,2276),(225682,1991),(225772,2560),(225862,1991),(225952,1991),(226042,2276),(226132,1707),(226222,2276),(226312,1423),(226402,1992),(226492,2276),(226582,1707),(226672,2846),(226762,1138),(226852,2846),(226942,1708),(227032,1138),(227122,1708),(227212,2562),(227302,2277),(227392,1423),(227482,2847),(227572,2847),(227663,3132),(227754,1993),(227845,854),(227936,1139),(228027,1993),(228118,1708),(228209,1993),(228300,1993),(228391,2563),(228482,2848),(228573,1993),(228664,2848),(228755,1993),(228846,1994),(228937,3418),(229028,1994),(229119,854),(229210,2848),(229301,2849),(229392,1424),(229483,2279),(229574,2564),(229665,2564),(229756,2849),(229847,3419),(229938,1139),(230029,2279),(230121,2564),(230213,1994),(230224,285)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt104) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert230224 : Span ⟨230224, 3676596124186260, 3679318811617435⟩ ⟨238416, 3802780102569360, 3805563787134508⟩ :=
  span_trace (rows := [(230316,2850),(230408,2850),(230500,1710),(230592,1995),(230684,1710),(230776,2280),(230868,2280),(230960,1995),(231052,2280),(231144,1710),(231236,855),(231328,2565),(231420,2280),(231512,2566),(231604,2566),(231696,1996),(231788,1140),(231880,2851),(231972,2281),(232064,1425),(232156,2566),(232248,1425),(232340,1140),(232432,2281),(232524,2567),(232617,1711),(232710,2281),(232803,1711),(232896,2567),(232989,1996),(233082,855),(233175,2282),(233268,1997),(233361,2853),(233454,1711),(233547,855),(233640,2282),(233733,2282),(233826,1141),(233919,1997),(234012,2282),(234105,1712),(234198,3139),(234291,2283),(234384,2568),(234477,1712),(234570,1998),(234663,2283),(234756,2283),(234849,2569),(234942,1998),(235035,3140),(235129,2283),(235223,1712),(235317,1998),(235411,1142),(235505,1713),(235599,2569),(235693,1998),(235787,1713),(235881,1998),(235975,1998),(236069,1999),(236163,1999),(236257,1427),(236351,2284),(236445,1713),(236539,2570),(236633,1428),(236727,2570),(236821,2570),(236915,2285),(237009,1428),(237103,2571),(237197,2285),(237291,2285),(237385,2285),(237479,857),(237573,1428),(237668,1142),(237763,2857),(237858,1714),(237953,1714),(238048,3429),(238143,2000),(238238,3429),(238333,2286),(238416,1714)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert238416 : Span ⟨238416, 3802780102569360, 3805563787134508⟩ ⟨246608, 3934873160661960, 3937715762928063⟩ :=
  span_trace (rows := [(238511,2572),(238606,1714),(238701,2000),(238796,2572),(238891,2572),(238986,2001),(239081,2001),(239176,1715),(239271,2287),(239366,2001),(239461,2573),(239556,2001),(239651,2573),(239746,2001),(239841,1715),(239936,2573),(240031,2287),(240127,2859),(240223,2287),(240319,2001),(240415,1715),(240511,2288),(240607,2002),(240703,1716),(240799,2574),(240895,2574),(240991,1716),(241087,2860),(241183,2002),(241279,2002),(241375,2860),(241471,2288),(241567,2574),(241663,2288),(241759,2002),(241855,2575),(241951,3433),(242047,1716),(242143,2289),(242239,2003),(242335,2003),(242431,2003),(242527,3148),(242624,1717),(242721,2575),(242818,2576),(242915,1717),(243012,1717),(243109,1717),(243206,2576),(243303,2003),(243400,1145),(243497,3149),(243594,2863),(243691,2004),(243788,2004),(243885,2290),(243982,1718),(244079,1718),(244176,2577),(244273,2290),(244370,2863),(244467,3150),(244564,2291),(244661,2577),(244758,2864),(244855,2004),(244952,2577),(245049,1718),(245147,1718),(245245,1718),(245343,2864),(245441,2005),(245539,2578),(245637,2291),(245735,2292),(245833,2292),(245931,2292),(246029,2292),(246127,1432),(246225,3152),(246323,2292),(246421,2005),(246519,1719),(246608,2292)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt105) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span001 : Span ⟨148304, 2364096292410600, 2366047505135785⟩ ⟨246608, 3934873160661960, 3937715762928063⟩ :=
  (span_trans (span_trans (span_trans cert148304 (span_trans cert156496 cert164688)) (span_trans cert172880 (span_trans cert181072 cert189264))) (span_trans (span_trans cert197456 (span_trans cert205648 cert213840)) (span_trans cert222032 (span_trans cert230224 cert238416))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert246608 : Span ⟨246608, 3934873160661960, 3937715762928063⟩ ⟨254800, 4065724099008000, 4068624232678904⟩ :=
  span_trace (rows := [(246706,2292),(246804,3152),(246902,2006),(247000,3152),(247098,2006),(247196,1146),(247294,2006),(247392,2579),(247490,2006),(247588,2006),(247687,2580),(247786,3153),(247885,2293),(247984,1720),(248083,3440),(248182,2867),(248281,2007),(248380,2580),(248479,2580),(248578,1720),(248677,2867),(248776,2294),(248875,3441),(248974,2007),(249073,1434),(249172,2581),(249271,2581),(249370,1721),(249469,3155),(249568,2581),(249667,1721),(249766,2295),(249865,2582),(249964,1721),(250063,3729),(250163,1721),(250263,1147),(250363,1721),(250463,1721),(250563,1147),(250663,860),(250763,3443),(250863,2869),(250963,2008),(251063,2869),(251163,2296),(251263,4018),(251363,2009),(251463,2009),(251563,3731),(251663,2296),(251763,1435),(251863,2296),(251963,2583),(252063,2296),(252163,2009),(252263,2296),(252363,2584),(252463,2871),(252563,1435),(252664,1722),(252765,2297),(252866,1722),(252967,3158),(253068,2010),(253169,2010),(253270,861),(253371,2297),(253472,2584),(253573,2872),(253674,2585),(253775,2585),(253876,2872),(253977,2585),(254078,3160),(254179,1723),(254280,2011),(254381,1723),(254482,2011),(254583,1436),(254684,1723),(254785,2873),(254800,287)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert254800 : Span ⟨254800, 4065724099008000, 4068624232678904⟩ ⟨262992, 4194919801888200, 4197875387519974⟩ :=
  span_trace (rows := [(254901,2873),(255002,2873),(255104,2873),(255206,3448),(255308,2011),(255410,1724),(255512,3161),(255614,2011),(255716,2874),(255818,1724),(255920,3161),(256022,2587),(256124,2299),(256226,3162),(256328,1149),(256430,2012),(256532,2299),(256634,2300),(256736,2300),(256838,1725),(256940,2012),(257042,1437),(257144,2300),(257246,2012),(257348,2875),(257450,2875),(257552,2300),(257655,1437),(257758,2588),(257861,1725),(257964,2588),(258067,2588),(258170,2876),(258273,1725),(258376,2876),(258479,2589),(258582,2876),(258685,2876),(258788,3164),(258891,1726),(258994,2589),(259097,1150),(259200,2877),(259303,2014),(259406,2014),(259509,2302),(259612,2014),(259715,3165),(259818,2590),(259921,1726),(260024,3453),(260128,1151),(260232,2878),(260336,1151),(260440,2302),(260544,2590),(260648,2590),(260752,2015),(260856,2015),(260960,2878),(261064,3166),(261168,1727),(261272,1727),(261376,2015),(261480,2879),(261584,2015),(261688,2591),(261792,2879),(261896,1439),(262000,1727),(262104,2015),(262208,3167),(262312,2016),(262416,3168),(262520,2304),(262625,2016),(262730,2880),(262835,2304),(262940,2016),(262992,864)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt109) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert262992 : Span ⟨262992, 4194919801888200, 4197875387519974⟩ ⟨271184, 4330041220010220, 4333050871317051⟩ :=
  span_trace (rows := [(263097,2304),(263202,2592),(263307,3169),(263412,2016),(263517,2304),(263622,3457),(263727,1440),(263832,2305),(263937,3169),(264042,2593),(264147,3169),(264252,1440),(264357,2881),(264462,1729),(264567,1729),(264672,2593),(264777,2305),(264882,2882),(264987,2594),(265092,2306),(265198,2882),(265304,2594),(265410,2017),(265516,2882),(265622,3171),(265728,1153),(265834,2883),(265940,2306),(266046,2306),(266152,3748),(266258,1730),(266364,2883),(266470,2018),(266576,1730),(266682,2883),(266788,2307),(266894,2307),(267000,4037),(267106,1153),(267212,2595),(267318,3172),(267424,2596),(267530,3750),(267637,3461),(267744,4038),(267851,2596),(267958,3173),(268065,2019),(268172,1731),(268279,2308),(268386,1154),(268493,1442),(268600,2596),(268707,1731),(268814,3751),(268921,3174),(269028,2597),(269135,2597),(269242,3463),(269349,2020),(269456,3174),(269563,2309),(269670,2309),(269777,2309),(269884,1443),(269991,2598),(270098,2309),(270206,2309),(270314,3464),(270422,2309),(270530,2309),(270638,3464),(270746,2598),(270854,2598),(270962,2310),(271070,2598),(271178,2310),(271184,288)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt111) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert271184 : Span ⟨271184, 4330041220010220, 4333050871317051⟩ ⟨279376, 4458676166821800, 4461737804352787⟩ :=
  span_trace (rows := [(271292,2887),(271400,1732),(271508,2599),(271616,2021),(271724,2310),(271832,2310),(271940,3177),(272048,2310),(272156,1444),(272264,3466),(272372,3755),(272480,2888),(272588,2311),(272697,1733),(272806,2022),(272915,2311),(273024,2889),(273133,3467),(273242,1733),(273351,2889),(273460,1155),(273569,2022),(273678,2022),(273787,2022),(273896,1734),(274005,3179),(274114,2312),(274223,3757),(274332,2023),(274441,2023),(274550,2023),(274659,1445),(274768,2890),(274877,4047),(274986,2312),(275095,2601),(275205,2602),(275315,2023),(275425,2891),(275535,2891),(275645,2891),(275755,2602),(275865,1735),(275975,3181),(276085,3759),(276195,2313),(276305,2313),(276415,2892),(276525,2603),(276635,2892),(276745,1735),(276855,3181),(276965,2892),(277075,2024),(277185,2314),(277295,2603),(277405,1735),(277515,2314),(277626,2603),(277737,2314),(277848,2893),(277959,2025),(278070,2314),(278181,2604),(278292,2893),(278403,2025),(278514,2604),(278625,3183),(278736,2315),(278847,3183),(278958,2894),(279069,1736),(279180,2894),(279291,1447),(279376,1447)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt112) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert279376 : Span ⟨279376, 4458676166821800, 4461737804352787⟩ ⟨287568, 4589421053649300, 4592533291113125⟩ :=
  span_trace (rows := [(279487,2605),(279598,2894),(279709,3184),(279820,1737),(279931,2026),(280042,2895),(280154,2316),(280266,2895),(280378,2605),(280490,1447),(280602,3474),(280714,3185),(280826,2316),(280938,3475),(281050,2606),(281162,2316),(281274,2896),(281386,3185),(281498,1158),(281610,3186),(281722,3475),(281834,3186),(281946,3186),(282058,2607),(282170,3186),(282282,1738),(282394,2897),(282506,2607),(282619,2028),(282732,2897),(282845,2028),(282958,2607),(283071,2607),(283184,3767),(283297,1738),(283410,1159),(283523,2318),(283636,2898),(283749,2028),(283862,3477),(283975,1739),(284088,2318),(284201,3478),(284314,2898),(284427,2319),(284540,3188),(284653,2609),(284766,4348),(284879,2899),(284992,2319),(285105,2319),(285219,2609),(285333,2609),(285447,1159),(285561,3769),(285675,3189),(285789,3189),(285903,1449),(286017,2610),(286131,2320),(286245,1160),(286359,1160),(286473,3480),(286587,3190),(286701,2900),(286815,3480),(286929,1160),(287043,1450),(287157,3191),(287271,3481),(287385,2901),(287499,1450),(287568,1450)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt114) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert287568 : Span ⟨287568, 4589421053649300, 4592533291113125⟩ ⟨295760, 4716635741889060, 4719797192986268⟩ :=
  span_trace (rows := [(287683,2030),(287798,1740),(287913,2901),(288028,1741),(288143,2031),(288258,2901),(288373,2321),(288488,2611),(288603,2902),(288718,2321),(288833,2612),(288948,2612),(289063,3773),(289178,3483),(289293,3192),(289408,2612),(289523,2612),(289638,2322),(289753,2322),(289868,2903),(289983,2322),(290098,3484),(290214,2903),(290330,1742),(290446,3193),(290562,3194),(290678,3774),(290794,2032),(290910,2613),(291026,2613),(291142,2613),(291258,2904),(291374,3194),(291490,2033),(291606,2614),(291722,2614),(291838,2323),(291954,2323),(292070,2614),(292186,2904),(292302,2033),(292418,2324),(292534,3195),(292651,2324),(292768,3486),(292885,2905),(293002,2033),(293119,2034),(293236,3196),(293353,2324),(293470,2324),(293587,1162),(293704,3196),(293821,2325),(293938,1743),(294055,3197),(294172,2615),(294289,3487),(294406,3778),(294523,2325),(294640,1162),(294757,2616),(294874,3488),(294991,3197),(295108,2616),(295226,2325),(295344,2907),(295462,2907),(295580,1744),(295698,1163),(295760,1453)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt113) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert295760 : Span ⟨295760, 4716635741889060, 4719797192986268⟩ ⟨303952, 4847969110672380, 4851178389114551⟩ :=
  span_trace (rows := [(295878,3780),(295996,3198),(296114,2326),(296232,2326),(296350,2908),(296468,1745),(296586,4071),(296704,2617),(296822,3781),(296940,2326),(297058,2617),(297176,2908),(297294,2036),(297412,2036),(297530,2909),(297649,2909),(297768,2036),(297887,2618),(298006,2909),(298125,2618),(298244,3200),(298363,2618),(298482,2327),(298601,2037),(298720,3201),(298839,2619),(298958,2037),(299077,2619),(299196,2619),(299315,2037),(299434,3492),(299553,2910),(299672,2037),(299791,3202),(299910,2328),(300029,2911),(300149,2037),(300269,2911),(300389,2911),(300509,3202),(300629,2329),(300749,4076),(300869,3202),(300989,2911),(301109,2329),(301229,2912),(301349,2912),(301469,2912),(301589,2621),(301709,3203),(301829,2329),(301949,3786),(302069,2038),(302189,2038),(302309,2912),(302429,1747),(302549,1456),(302670,3787),(302791,2330),(302912,3204),(303033,4370),(303154,2913),(303275,1456),(303396,4370),(303517,2622),(303638,3496),(303759,3496),(303880,2331),(303952,1457)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt114) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert303952 : Span ⟨303952, 4847969110672380, 4851178389114551⟩ ⟨312144, 4977959853368040, 4981215572858875⟩ :=
  span_trace (rows := [(304073,3497),(304194,2622),(304315,2331),(304436,3205),(304557,3788),(304678,2331),(304799,3206),(304920,3497),(305041,3497),(305163,2915),(305285,2040),(305407,2915),(305529,3789),(305651,3206),(305773,2623),(305895,2624),(306017,2040),(306139,2624),(306261,3207),(306383,2624),(306505,3499),(306627,2624),(306749,2916),(306871,2916),(306993,3208),(307115,2624),(307237,2624),(307359,3500),(307481,2916),(307603,2333),(307726,3208),(307849,1750),(307972,2333),(308095,2042),(308218,2625),(308341,3500),(308464,1750),(308587,4084),(308710,2042),(308833,2334),(308956,3209),(309079,2917),(309202,3209),(309325,3501),(309448,2042),(309571,3793),(309694,2626),(309817,2626),(309940,2626),(310063,2043),(310187,2918),(310311,2335),(310435,2627),(310559,3502),(310683,2043),(310807,3795),(310931,3211),(311055,2627),(311179,2043),(311303,2919),(311427,2627),(311551,2043),(311675,2335),(311799,3211),(311923,2336),(312047,2920),(312144,2044)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt116) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert312144 : Span ⟨312144, 4977959853368040, 4981215572858875⟩ ⟨320336, 5115523922152380, 5118825389555624⟩ :=
  span_trace (rows := [(312268,3504),(312392,3504),(312516,2336),(312641,3504),(312766,3212),(312891,2336),(313016,3505),(313141,2336),(313266,2628),(313391,4089),(313516,1460),(313641,4382),(313766,3213),(313891,2337),(314016,4382),(314141,2629),(314266,3798),(314391,2045),(314516,2921),(314641,3506),(314766,2337),(314891,2337),(315016,2922),(315142,2630),(315268,2338),(315394,2338),(315520,3215),(315646,4091),(315772,2630),(315898,2630),(316024,2338),(316150,3215),(316276,3507),(316402,2631),(316528,3215),(316654,2631),(316780,3508),(316906,3508),(317032,3216),(317158,2046),(317284,3508),(317410,2631),(317536,2924),(317663,3509),(317790,4094),(317917,2047),(318044,3509),(318171,1754),(318298,4387),(318425,3509),(318552,2047),(318679,3510),(318806,2925),(318933,4095),(319060,2340),(319187,3510),(319314,2340),(319441,4095),(319568,3218),(319695,3218),(319822,2925),(319949,2925),(320076,3511),(320204,3218),(320332,3804),(320336,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt118) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert320336 : Span ⟨320336, 5115523922152380, 5118825389555624⟩ ⟨328528, 5247478350808980, 5250824179822178⟩ :=
  span_trace (rows := [(320464,2341),(320592,2926),(320720,3219),(320848,2341),(320976,2926),(321104,2634),(321232,2926),(321360,3512),(321488,3219),(321616,2341),(321744,3219),(321872,3220),(322000,2341),(322128,4098),(322256,2927),(322384,2049),(322512,2635),(322641,4684),(322770,2049),(322899,2635),(323028,3513),(323157,2928),(323286,2049),(323415,2928),(323544,2635),(323673,3221),(323802,2635),(323931,2343),(324060,2050),(324189,3514),(324318,2929),(324447,3515),(324576,3222),(324705,3515),(324834,3222),(324963,3222),(325092,4394),(325222,2929),(325352,3222),(325482,2636),(325612,2637),(325742,3516),(325872,3223),(326002,3809),(326132,2637),(326262,3516),(326392,1465),(326522,2051),(326652,3809),(326782,3516),(326912,2051),(327042,3810),(327172,1758),(327302,2931),(327432,3810),(327562,4397),(327693,3224),(327824,2931),(327955,3811),(328086,2931),(328217,2638),(328348,3225),(328479,2638),(328528,1172)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt119) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert328528 : Span ⟨328528, 5247478350808980, 5250824179822178⟩ ⟨336720, 5378061734343540, 5381450538670352⟩ :=
  span_trace (rows := [(328659,2932),(328790,2639),(328921,3225),(329052,1466),(329183,3225),(329314,4105),(329445,2639),(329576,2346),(329707,4106),(329838,2932),(329969,2933),(330100,3519),(330232,3226),(330364,3520),(330496,2640),(330628,2346),(330760,3813),(330892,3520),(331024,2053),(331156,2933),(331288,3520),(331420,3227),(331552,3521),(331684,2640),(331816,2934),(331948,3521),(332080,2934),(332212,3815),(332344,2641),(332476,2934),(332608,2347),(332741,2347),(332874,2641),(333007,2935),(333140,3815),(333273,2641),(333406,3229),(333539,4403),(333672,2054),(333805,4403),(333938,1761),(334071,3229),(334204,2936),(334337,2348),(334470,3229),(334603,2936),(334736,3523),(334869,2936),(335002,2936),(335136,4404),(335270,2643),(335404,2349),(335538,3230),(335672,3230),(335806,2349),(335940,3230),(336074,2349),(336208,3524),(336342,3231),(336476,2350),(336610,4112),(336720,2937)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt120) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert336720 : Span ⟨336720, 5378061734343540, 5381450538670352⟩ ⟨344912, 5508487773468240, 5511918859961258⟩ :=
  span_trace (rows := [(336854,3525),(336988,3231),(337122,3525),(337256,2056),(337390,4113),(337524,2644),(337659,3232),(337794,3232),(337929,3820),(338064,2350),(338199,2938),(338334,4702),(338469,3820),(338604,2939),(338739,2351),(338874,3233),(339009,1763),(339144,3233),(339279,2939),(339414,2351),(339549,1763),(339684,4115),(339819,2645),(339954,2351),(340089,3528),(340225,2940),(340361,2352),(340497,3528),(340633,3234),(340769,2646),(340905,3822),(341041,4116),(341177,2352),(341313,3823),(341449,2646),(341585,2941),(341721,3529),(341857,3235),(341993,3235),(342129,2941),(342265,3529),(342401,3824),(342537,2941),(342674,2941),(342811,2647),(342948,2941),(343085,2647),(343222,2942),(343359,3824),(343496,2942),(343633,4119),(343770,2354),(343907,3531),(344044,2942),(344181,2942),(344318,4708),(344455,2942),(344592,1765),(344729,3237),(344866,3531),(344912,1177)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt119) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span002 : Span ⟨246608, 3934873160661960, 3937715762928063⟩ ⟨344912, 5508487773468240, 5511918859961258⟩ :=
  (span_trans (span_trans (span_trans cert246608 (span_trans cert254800 cert262992)) (span_trans cert271184 (span_trans cert279376 cert287568))) (span_trans (span_trans cert295760 (span_trans cert303952 cert312144)) (span_trans cert320336 (span_trans cert328528 cert336720))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert344912 : Span ⟨344912, 5508487773468240, 5511918859961258⟩ ⟨353104, 5641199811992580, 5644671794360740⟩ :=
  span_trace (rows := [(345049,4120),(345187,2060),(345325,2649),(345463,2060),(345601,3826),(345739,4121),(345877,3238),(346015,2944),(346153,3532),(346291,2649),(346429,4710),(346567,3827),(346705,3238),(346843,2061),(346981,3239),(347119,2944),(347257,5006),(347395,2061),(347533,2650),(347672,3239),(347811,2945),(347950,2650),(348089,5007),(348228,2356),(348367,3240),(348506,4123),(348645,3534),(348784,2651),(348923,3240),(349062,2356),(349201,3535),(349340,2356),(349479,4419),(349618,3241),(349757,2357),(349896,3535),(350035,4420),(350175,2357),(350315,2652),(350455,3536),(350595,2357),(350735,3241),(350875,3536),(351015,3536),(351155,4126),(351295,3242),(351435,3831),(351575,2947),(351715,2358),(351855,4127),(351995,2947),(352135,3832),(352275,2948),(352415,4127),(352555,3832),(352696,2653),(352837,3243),(352978,3243),(353104,2653)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt121) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert353104 : Span ⟨353104, 5641199811992580, 5644671794360740⟩ ⟨361296, 5768425590587220, 5771937775675426⟩ :=
  span_trace (rows := [(353245,3243),(353386,2359),(353527,3538),(353668,3243),(353809,3539),(353950,3834),(354091,3539),(354232,2654),(354373,4719),(354514,3539),(354655,2654),(354796,3834),(354937,2949),(355078,5015),(355220,2950),(355362,2360),(355504,2950),(355646,4130),(355788,3245),(355930,2950),(356072,2360),(356214,3540),(356356,2950),(356498,2360),(356640,2951),(356782,2360),(356924,2065),(357066,3541),(357208,3541),(357350,3541),(357492,2361),(357634,4132),(357777,4427),(357920,3542),(358063,2066),(358206,2952),(358349,4723),(358492,2952),(358635,2952),(358778,4133),(358921,4133),(359064,3543),(359207,3247),(359350,3543),(359493,3543),(359636,3248),(359779,3248),(359922,1771),(360065,2362),(360209,2953),(360353,3839),(360497,2067),(360641,2362),(360785,1772),(360929,3249),(361073,3840),(361217,2363),(361296,1772)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt122) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert361296 : Span ⟨361296, 5768425590587220, 5771937775675426⟩ ⟨369488, 5900385564421260, 5903937259089161⟩ :=
  span_trace (rows := [(361440,3840),(361584,4431),(361728,2658),(361872,2954),(362016,4136),(362160,3545),(362304,3545),(362448,4727),(362592,2068),(362737,2363),(362882,2659),(363027,3841),(363172,3250),(363317,3250),(363462,4137),(363607,4433),(363752,2660),(363897,3546),(364042,3546),(364187,2955),(364332,3251),(364477,4138),(364622,3251),(364767,3843),(364912,2365),(365057,3547),(365203,3547),(365349,3252),(365495,4139),(365641,4435),(365787,2661),(365933,2661),(366079,2957),(366225,4435),(366371,3844),(366517,4140),(366663,1774),(366809,3253),(366955,4436),(367101,3844),(367247,3845),(367393,3253),(367539,2366),(367686,4141),(367833,4141),(367980,2958),(368127,3254),(368274,3550),(368421,2958),(368568,3254),(368715,2662),(368862,3550),(369009,2367),(369156,3550),(369303,3550),(369450,2071),(369488,591)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt124) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert369488 : Span ⟨369488, 5900385564421260, 5903937259089161⟩ ⟨377680, 6029704647499500, 6033295158596105⟩ :=
  span_trace (rows := [(369635,1479),(369782,2959),(369929,3551),(370076,4143),(370224,3847),(370372,887),(370520,4735),(370668,3847),(370816,2664),(370964,2664),(371112,2368),(371260,4144),(371408,4144),(371556,2664),(371704,2960),(371852,2368),(372000,3848),(372148,3256),(372296,3553),(372444,3553),(372592,2368),(372741,4441),(372890,4738),(373039,2961),(373188,3257),(373337,3553),(373486,3553),(373635,2961),(373784,3258),(373933,1777),(374082,4443),(374231,4146),(374380,3258),(374529,2369),(374678,2962),(374827,4739),(374976,3258),(375125,5629),(375275,4444),(375425,3259),(375575,4444),(375725,3259),(375875,2963),(376025,3852),(376175,3259),(376325,2667),(376475,2370),(376625,3852),(376775,4149),(376925,4445),(377075,3260),(377225,2963),(377375,3853),(377525,2371),(377676,3853),(377680,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt125) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert377680 : Span ⟨377680, 6029704647499500, 6033295158596105⟩ ⟨385872, 6159856893488100, 6163484834720249⟩ :=
  span_trace (rows := [(377831,4150),(377982,2075),(378133,2964),(378284,4446),(378435,2075),(378586,4150),(378737,3261),(378888,3261),(379039,4447),(379190,3854),(379341,2668),(379492,3558),(379643,3558),(379794,4151),(379945,3855),(380096,2669),(380248,3558),(380400,4152),(380552,2965),(380704,2669),(380856,3262),(381008,3856),(381160,2669),(381312,3559),(381464,4449),(381616,3559),(381768,3856),(381920,2373),(382072,3560),(382224,2076),(382376,3560),(382528,2670),(382681,4154),(382834,3857),(382987,3560),(383140,4154),(383293,3264),(383446,2967),(383599,3264),(383752,3858),(383905,4155),(384058,3858),(384211,4155),(384364,4155),(384517,3562),(384670,2968),(384823,3859),(384976,3265),(385129,3562),(385283,3562),(385437,3859),(385591,3859),(385745,3266),(385872,2672)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt126) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert385872 : Span ⟨385872, 6159856893488100, 6163484834720249⟩ ⟨394064, 6294554798683140, 6298219476910210⟩ :=
  span_trace (rows := [(386026,3266),(386180,4751),(386334,3563),(386488,3860),(386642,3860),(386796,3266),(386950,2078),(387104,3860),(387258,3564),(387412,2970),(387566,2673),(387721,3564),(387876,2970),(388031,2673),(388186,4455),(388341,3267),(388496,3564),(388651,2376),(388806,3862),(388961,3862),(389116,3862),(389271,3565),(389426,2971),(389581,4754),(389736,2971),(389891,3565),(390046,4457),(390202,4457),(390358,3269),(390514,5646),(390670,1783),(390826,4458),(390982,3269),(391138,4161),(391294,3864),(391450,3864),(391606,2080),(391762,4756),(391918,3567),(392074,3270),(392230,4459),(392386,5351),(392542,3270),(392699,3270),(392856,4162),(393013,4162),(393170,4460),(393327,3865),(393484,3271),(393641,4758),(393798,4460),(393955,3271),(394064,2676)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt128) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert394064 : Span ⟨394064, 6294554798683140, 6298219476910210⟩ ⟨402256, 6421422220185720, 6425122942249233⟩ :=
  span_trace (rows := [(394221,2974),(394378,3569),(394535,2974),(394692,3271),(394849,4759),(395006,3272),(395164,4462),(395322,4164),(395480,2974),(395638,3272),(395796,2975),(395954,2975),(396112,3570),(396270,3570),(396428,3570),(396586,3868),(396744,4165),(396902,1487),(397060,4166),(397218,3273),(397376,4166),(397534,2976),(397693,3571),(397852,4166),(398011,2976),(398170,4464),(398329,3869),(398488,4762),(398647,3869),(398806,2679),(398965,3572),(399124,3870),(399283,5061),(399442,2679),(399601,4168),(399760,3870),(399919,3572),(400078,3573),(400238,3275),(400398,4168),(400558,2382),(400718,3871),(400878,3275),(401038,2680),(401198,3573),(401358,3871),(401518,2680),(401678,3574),(401838,2680),(401998,4170),(402158,4170),(402256,1489)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt126) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert402256 : Span ⟨402256, 6421422220185720, 6425122942249233⟩ ⟨410448, 6550968655539000, 6554704728295640⟩ :=
  span_trace (rows := [(402416,4468),(402576,3276),(402737,2681),(402898,5064),(403059,3277),(403220,3277),(403381,3873),(403542,2383),(403703,4469),(403864,3277),(404025,4469),(404186,2979),(404347,4171),(404508,4470),(404669,2086),(404830,2682),(404991,3278),(405152,3278),(405314,4172),(405476,3278),(405638,3874),(405800,5067),(405962,3875),(406124,3577),(406286,2682),(406448,3577),(406610,4471),(406772,2981),(406934,2683),(407096,2385),(407258,4174),(407420,4472),(407582,3578),(407745,4174),(407908,4174),(408071,3876),(408234,4175),(408397,3578),(408560,4175),(408723,4175),(408886,3280),(409049,4175),(409212,2684),(409375,4175),(409538,4176),(409701,2983),(409864,4474),(410027,4773),(410191,3281),(410355,4176),(410448,2088)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt128) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert410448 : Span ⟨410448, 6550968655539000, 6554704728295640⟩ ⟨418640, 6682164088033500, 6685934818338465⟩ :=
  span_trace (rows := [(410612,3580),(410776,4475),(410940,2983),(411104,4177),(411268,4177),(411432,2685),(411596,4476),(411760,5073),(411924,2984),(412088,4774),(412252,4775),(412416,3283),(412580,2686),(412745,3880),(412910,2686),(413075,3283),(413240,4776),(413405,2089),(413570,3582),(413735,3283),(413900,3880),(414065,3284),(414230,4179),(414395,4179),(414560,4180),(414725,5075),(414890,4180),(415055,3881),(415221,5076),(415387,2388),(415553,3583),(415719,5076),(415885,3583),(416051,3882),(416217,2986),(416383,2986),(416549,6272),(416715,2688),(416881,2987),(417047,2987),(417213,3883),(417379,4182),(417545,3584),(417712,3584),(417879,4481),(418046,4780),(418213,4182),(418380,4481),(418547,2689),(418640,2390)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt129) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert418640 : Span ⟨418640, 6682164088033500, 6685934818338465⟩ ⟨426832, 6812519426145840, 6816324120850737⟩ :=
  span_trace (rows := [(418807,3884),(418974,5079),(419141,3287),(419308,4183),(419475,3885),(419642,5080),(419809,3586),(419976,3287),(420143,2689),(420311,3586),(420479,5380),(420647,3288),(420815,4483),(420983,2989),(421151,4185),(421319,3288),(421487,4484),(421655,2989),(421823,4484),(421991,2391),(422159,5082),(422327,3887),(422495,3289),(422663,3289),(422832,3588),(423001,4485),(423170,4186),(423339,5083),(423508,4486),(423677,3289),(423846,3888),(424015,4486),(424184,4486),(424353,4486),(424522,2692),(424691,3888),(424860,4487),(425029,3888),(425199,3589),(425369,4188),(425539,4487),(425709,2692),(425879,4188),(426049,2992),(426219,3590),(426389,3291),(426559,2992),(426729,3291),(426832,3291)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt130) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert426832 : Span ⟨426832, 6812519426145840, 6816324120850737⟩ ⟨435024, 6948675713007600, 6952513678973617⟩ :=
  span_trace (rows := [(427002,4488),(427172,3591),(427342,3890),(427512,4489),(427683,3292),(427854,3292),(428025,5088),(428196,4489),(428367,3292),(428538,2993),(428709,4789),(428880,3891),(429051,2095),(429222,3592),(429393,4191),(429564,5688),(429735,5089),(429906,3892),(430077,5090),(430249,2096),(430421,3593),(430593,3892),(430765,4192),(430937,5390),(431109,4791),(431281,3893),(431453,4492),(431625,3294),(431797,3294),(431969,5091),(432141,4792),(432313,4193),(432485,4792),(432657,4493),(432830,3594),(433003,4194),(433176,3894),(433349,4793),(433522,4793),(433695,3895),(433868,3895),(434041,3595),(434214,3595),(434387,5094),(434560,3595),(434733,3895),(434906,4495),(435024,3596)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt131) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert435024 : Span ⟨435024, 6948675713007600, 6952513678973617⟩ ⟨443216, 7079836488143100, 7083707032215849⟩ :=
  span_trace (rows := [(435198,4495),(435372,4195),(435546,3596),(435720,5395),(435894,4496),(436068,3596),(436242,3597),(436416,3297),(436590,4496),(436764,4496),(436938,2698),(437112,4197),(437286,4197),(437460,2998),(437634,4197),(437809,3897),(437984,3598),(438159,2698),(438334,4198),(438509,3298),(438684,4798),(438859,3598),(439034,4498),(439209,2999),(439384,3299),(439559,3899),(439734,4798),(439909,4799),(440084,3299),(440260,4199),(440436,4499),(440612,4799),(440788,4199),(440964,3900),(441140,4800),(441316,3900),(441492,3000),(441668,4500),(441844,3900),(442020,3600),(442196,4801),(442372,4201),(442548,3901),(442725,3601),(442902,5101),(443079,5101),(443216,3601)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt133) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span003 : Span ⟨344912, 5508487773468240, 5511918859961258⟩ ⟨443216, 7079836488143100, 7083707032215849⟩ :=
  (span_trans (span_trans (span_trans cert344912 (span_trans cert353104 cert361296)) (span_trans cert369488 (span_trans cert377680 cert385872))) (span_trans (span_trans cert394064 (span_trans cert402256 cert410448)) (span_trans cert418640 (span_trans cert426832 cert435024))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert443216 : Span ⟨443216, 7079836488143100, 7083707032215849⟩ ⟨451408, 7210763672678940, 7214666101710903⟩ :=
  span_trace (rows := [(443393,5102),(443570,4802),(443747,3301),(443924,5402),(444101,3902),(444278,4202),(444455,4202),(444632,5103),(444809,3602),(444986,5403),(445163,3602),(445341,3902),(445519,2702),(445697,3903),(445875,3903),(446053,3603),(446231,3903),(446409,4203),(446587,3303),(446765,3003),(446943,3904),(447121,3603),(447299,4204),(447477,4204),(447655,3303),(447834,4205),(448013,3904),(448192,4505),(448371,3604),(448550,2403),(448729,3304),(448908,4806),(449087,3304),(449266,5407),(449445,5107),(449624,3304),(449803,4506),(449982,3605),(450161,4807),(450341,4807),(450521,5408),(450701,4207),(450881,5409),(451061,4808),(451241,3305),(451408,3907)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt134) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert451408 : Span ⟨451408, 7210763672678940, 7214666101710903⟩ ⟨459600, 7337287986327420, 7341222300312245⟩ :=
  span_trace (rows := [(451588,3306),(451768,4808),(451948,5410),(452128,3306),(452308,4208),(452488,2104),(452668,4208),(452849,3607),(453030,3006),(453211,3908),(453392,4810),(453573,2405),(453754,4509),(453935,3908),(454116,4209),(454297,4209),(454478,3608),(454659,3909),(454840,3307),(455021,5112),(455203,3608),(455385,4811),(455567,5413),(455749,4511),(455931,3308),(456113,5113),(456295,3007),(456477,3609),(456659,6016),(456841,3609),(457023,4211),(457205,4211),(457387,4512),(457569,4512),(457752,4212),(457935,3309),(458118,3610),(458301,3008),(458484,4212),(458667,4513),(458850,3611),(459033,6319),(459216,3009),(459399,5116),(459582,3009),(459600,300)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt135) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert459600 : Span ⟨459600, 7337287986327420, 7341222300312245⟩ ⟨467792, 7466073346077060, 7470038851870828⟩ :=
  span_trace (rows := [(459783,3912),(459966,3611),(460149,3912),(460333,3611),(460517,3612),(460701,4214),(460885,3612),(461069,6020),(461253,3311),(461437,5117),(461621,3612),(461805,3311),(461989,3612),(462173,3311),(462357,3312),(462541,4817),(462726,5420),(462911,4215),(463096,2409),(463281,3613),(463466,5420),(463651,4216),(463836,4517),(464021,5120),(464206,4517),(464391,4517),(464576,4216),(464761,3915),(464946,5723),(465131,5723),(465317,5121),(465503,3313),(465689,3615),(465875,3615),(466061,4519),(466247,4218),(466433,3916),(466619,3916),(466805,3917),(466991,2711),(467177,4218),(467363,3917),(467549,5424),(467736,5424),(467792,1506)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt134) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert467792 : Span ⟨467792, 7466073346077060, 7470038851870828⟩ ⟨475984, 7602556798407780, 7606552802874416⟩ :=
  span_trace (rows := [(467979,4821),(468166,5123),(468353,3918),(468540,3918),(468727,6028),(468914,5425),(469101,2712),(469288,4521),(469475,3918),(469662,3918),(469849,4823),(470036,3316),(470224,5426),(470412,4522),(470600,6030),(470788,4522),(470976,4824),(471164,3618),(471352,4523),(471540,4523),(471728,5428),(471916,3920),(472104,4222),(472292,4825),(472480,4523),(472668,3016),(472857,4825),(473046,3619),(473235,4222),(473424,4222),(473613,5429),(473802,3318),(473991,5128),(474180,5128),(474369,3921),(474558,4827),(474747,3922),(474936,4827),(475125,4224),(475315,4525),(475505,5129),(475695,5129),(475885,5431),(475984,2715)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt135) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert475984 : Span ⟨475984, 7602556798407780, 7606552802874416⟩ ⟨484176, 7733987207796300, 7738013017781333⟩ :=
  span_trace (rows := [(476174,5431),(476364,3621),(476554,3923),(476744,5130),(476934,4225),(477124,3621),(477314,3018),(477504,3320),(477695,4527),(477886,5131),(478077,3622),(478268,4830),(478459,5433),(478650,3924),(478841,5132),(479032,5736),(479223,3321),(479414,4227),(479605,5132),(479796,3019),(479987,4831),(480178,5737),(480370,3019),(480562,6039),(480754,3321),(480946,3926),(481138,5436),(481330,4832),(481522,3926),(481714,4530),(481906,4832),(482098,3624),(482290,4228),(482482,4531),(482674,5135),(482867,6041),(483060,3021),(483253,4833),(483446,4229),(483639,4229),(483832,5438),(484025,3625),(484176,3928)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt136) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert484176 : Span ⟨484176, 7733987207796300, 7738013017781333⟩ ⟨492368, 7861816717584720, 7865872333082955⟩ :=
  span_trace (rows := [(484369,4230),(484562,3928),(484755,3928),(484948,2417),(485141,4533),(485335,2417),(485529,4533),(485723,3626),(485917,3324),(486111,4231),(486305,3929),(486499,5440),(486693,6045),(486887,3929),(487081,5139),(487275,3627),(487469,5139),(487663,4232),(487858,5441),(488053,4232),(488248,4837),(488443,6349),(488638,3628),(488833,5745),(489028,3931),(489223,4233),(489418,4233),(489613,4536),(489808,4536),(490003,5746),(490199,3931),(490395,4536),(490591,5746),(490787,3629),(490983,4537),(491179,4234),(491375,5142),(491571,4235),(491767,4840),(491963,4235),(492159,4840),(492355,2420),(492368,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt137) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert492368 : Span ⟨492368, 7861816717584720, 7865872333082955⟩ ⟨500560, 7996517395368480, 8000602123242649⟩ :=
  span_trace (rows := [(492564,4840),(492761,5143),(492958,3328),(493155,5446),(493352,5446),(493549,3933),(493746,4539),(493943,4841),(494140,4539),(494337,4236),(494534,4539),(494731,6355),(494928,4539),(495125,3934),(495323,4842),(495521,5448),(495719,6054),(495917,4843),(496115,4540),(496313,4540),(496511,4843),(496709,2724),(496907,4541),(497105,3935),(497303,5449),(497501,4238),(497700,5147),(497899,5147),(498098,3936),(498297,3633),(498496,4542),(498695,5148),(498894,4239),(499093,4542),(499292,5754),(499491,4240),(499690,6057),(499889,4240),(500088,4240),(500288,5452),(500488,5149),(500560,1211)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt138) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert500560 : Span ⟨500560, 7996517395368480, 8000602123242649⟩ ⟨508752, 8125087186345140, 8129200333439217⟩ :=
  span_trace (rows := [(500760,4241),(500960,5755),(501160,4847),(501360,5150),(501560,3332),(501760,4241),(501960,4241),(502160,4847),(502360,3333),(502560,4242),(502761,3939),(502962,4545),(503163,3333),(503364,4545),(503565,4849),(503766,3939),(503967,5758),(504168,4849),(504369,4849),(504570,3940),(504771,3940),(504972,5456),(505173,6062),(505375,5456),(505577,4850),(505779,5456),(505981,4244),(506183,3335),(506385,4547),(506587,4851),(506789,4851),(506991,4851),(507193,5154),(507395,3942),(507597,3942),(507800,4548),(508003,4549),(508206,4245),(508409,5155),(508612,4852),(508752,2426)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt139) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert508752 : Span ⟨508752, 8125087186345140, 8129200333439217⟩ ⟨516944, 8255921489158860, 8260063055476112⟩ :=
  span_trace (rows := [(508955,4852),(509158,4853),(509361,3639),(509564,4550),(509767,6066),(509970,4853),(510173,4853),(510377,4853),(510581,4247),(510785,4247),(510989,3944),(511193,5461),(511397,5158),(511601,5765),(511805,3944),(512009,4855),(512213,3034),(512417,2731),(512621,6069),(512826,5159),(513031,5159),(513236,4856),(513441,6070),(513646,3035),(513851,5463),(514056,4553),(514261,5463),(514466,4553),(514671,4857),(514876,6071),(515081,2125),(515287,3946),(515493,3643),(515699,5161),(515905,4857),(516111,3947),(516317,5769),(516523,6073),(516729,6073),(516935,3947),(516944,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt141) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert516944 : Span ⟨516944, 8255921489158860, 8260063055476112⟩ ⟨525136, 8389015451779380, 8393184744175886⟩ :=
  span_trace (rows := [(517150,5162),(517356,5770),(517562,6681),(517769,5163),(517976,3644),(518183,5770),(518390,4556),(518597,4556),(518804,5163),(519011,4252),(519218,4556),(519425,5164),(519632,5164),(519839,4556),(520046,5164),(520254,3341),(520462,6684),(520670,3646),(520878,4557),(521086,5165),(521294,4557),(521502,5469),(521710,5469),(521918,5773),(522126,4254),(522334,5470),(522542,4862),(522751,4862),(522960,5470),(523169,3343),(523378,3343),(523587,5471),(523796,5471),(524005,3951),(524214,5167),(524423,5472),(524632,3040),(524841,3952),(525050,7296),(525136,608)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt142) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert525136 : Span ⟨525136, 8389015451779380, 8393184744175886⟩ ⟨533328, 8522270224545660, 8526466549874471⟩ :=
  span_trace (rows := [(525346,4864),(525556,6385),(525766,4864),(525976,5169),(526186,4865),(526396,5473),(526606,4865),(526816,6082),(527026,4865),(527236,5170),(527446,5170),(527656,4258),(527867,3953),(528078,4866),(528289,4562),(528500,4562),(528711,4562),(528922,4258),(529133,6084),(529344,4867),(529555,4259),(529766,5172),(529977,3955),(530188,5172),(530400,6085),(530612,5172),(530824,4868),(531036,4868),(531248,4564),(531460,3956),(531672,4564),(531884,4869),(532096,4260),(532308,4869),(532520,5174),(532733,5782),(532946,4565),(533159,5174),(533328,5174)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt143) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert533328 : Span ⟨533328, 8522270224545660, 8526466549874471⟩ ⟨541520, 8649132100870800, 8653355459122693⟩ :=
  span_trace (rows := [(533541,3043),(533754,4566),(533967,4566),(534180,6392),(534393,4566),(534606,3957),(534819,4566),(535032,4566),(535246,5176),(535460,3044),(535674,5480),(535888,4567),(536102,5481),(536316,5785),(536530,5481),(536744,5177),(536958,6395),(537172,5786),(537386,4568),(537600,3045),(537815,4873),(538030,3655),(538245,4873),(538460,5482),(538675,5178),(538890,5787),(539105,3960),(539320,6092),(539535,4569),(539750,4570),(539965,3960),(540180,3960),(540396,6093),(540612,4570),(540828,5484),(541044,3351),(541260,4570),(541476,4875),(541520,914)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt141) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span004 : Span ⟨443216, 7079836488143100, 7083707032215849⟩ ⟨541520, 8649132100870800, 8653355459122693⟩ :=
  (span_trans (span_trans (span_trans cert443216 (span_trans cert451408 cert459600)) (span_trans cert467792 (span_trans cert475984 cert484176))) (span_trans (span_trans cert492368 (span_trans cert500560 cert508752)) (span_trans cert516944 (span_trans cert525136 cert533328))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert541520 : Span ⟨541520, 8649132100870800, 8653355459122693⟩ ⟨549712, 8780157712306200, 8784407410340001⟩ :=
  span_trace (rows := [(541736,6399),(541952,4266),(542168,7009),(542384,4266),(542600,5486),(542817,3962),(543034,5486),(543251,5181),(543468,5486),(543685,4877),(543902,6706),(544119,4267),(544336,3963),(544553,4268),(544770,3963),(544987,5792),(545204,4573),(545422,2744),(545640,5793),(545858,4573),(546076,5793),(546294,5489),(546512,3964),(546730,5489),(546948,3964),(547166,4269),(547384,4879),(547602,6099),(547821,5490),(548040,3965),(548259,4880),(548478,5185),(548697,5490),(548916,6101),(549135,4575),(549354,5491),(549573,5186),(549712,3661)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt142) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert549712 : Span ⟨549712, 8780157712306200, 8784407410340001⟩ ⟨557904, 8910483938236980, 8914759976051680⟩ :=
  span_trace (rows := [(549931,4576),(550150,5186),(550370,4881),(550590,4576),(550810,5797),(551030,6102),(551250,4882),(551470,4272),(551690,5187),(551910,5188),(552130,6408),(552350,3967),(552570,4272),(552791,4883),(553012,4578),(553233,6409),(553454,3968),(553675,6410),(553896,4884),(554117,5189),(554338,5189),(554559,3663),(554780,6106),(555001,6106),(555223,4579),(555445,4885),(555667,3053),(555889,4885),(556111,4274),(556333,5801),(556555,3969),(556777,7023),(556999,7024),(557221,4275),(557443,4275),(557665,4886),(557888,5497),(557904,916)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt143) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert557904 : Span ⟨557904, 8910483938236980, 8914759976051680⟩ ⟨566096, 9040110778663140, 9044412463110549⟩ :=
  span_trace (rows := [(558127,3970),(558350,4887),(558573,5498),(558796,5192),(559019,4276),(559242,5193),(559465,4276),(559688,7026),(559911,5193),(560134,5499),(560358,7332),(560582,4888),(560806,5805),(561030,4583),(561254,5500),(561478,4278),(561702,2444),(561926,3972),(562150,4584),(562374,6112),(562598,5501),(562823,6723),(563048,6418),(563273,4584),(563498,4584),(563723,3668),(563948,4890),(564173,5196),(564398,6113),(564623,4891),(564848,4280),(565073,5503),(565299,5197),(565525,7032),(565751,4892),(565977,4586),(566096,2446)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt144) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert566096 : Span ⟨566096, 9040110778663140, 9044412463110549⟩ ⟨574288, 9172212847669080, 9176540178752769⟩ :=
  span_trace (rows := [(566322,4586),(566548,4892),(566774,6421),(567000,4281),(567226,4587),(567452,4281),(567678,5199),(567905,5505),(568132,4893),(568359,5811),(568586,4588),(568813,4588),(569040,5200),(569267,7341),(569494,3364),(569721,5506),(569948,6730),(570175,6424),(570403,3977),(570631,6730),(570859,6425),(571087,4895),(571315,5201),(571543,4283),(571771,4895),(571999,5814),(572227,5202),(572455,5814),(572683,7038),(572912,5814),(573141,4284),(573370,4590),(573599,6121),(573828,4591),(574057,5815),(574286,4897),(574288,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt145) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert574288 : Span ⟨574288, 9172212847669080, 9176540178752769⟩ ⟨582480, 9304031419478400, 9308383704050779⟩ :=
  span_trace (rows := [(574517,5203),(574746,5816),(574975,4285),(575204,4898),(575434,5204),(575664,5204),(575894,5817),(576124,5511),(576354,5511),(576584,6123),(576814,6736),(577044,3674),(577274,5205),(577504,5205),(577735,5205),(577966,6124),(578197,4287),(578428,5512),(578659,6431),(578890,5819),(579121,4594),(579352,4288),(579583,6432),(579814,5820),(580045,5207),(580277,3982),(580509,4901),(580741,5820),(580973,6127),(581205,5821),(581437,5821),(581669,5208),(581901,5821),(582133,4596),(582365,5209),(582480,2757)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt146) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert582480 : Span ⟨582480, 9304031419478400, 9308383704050779⟩ ⟨590672, 9437264704682100, 9441641249598029⟩ :=
  span_trace (rows := [(582712,4290),(582945,6128),(583178,5516),(583411,6129),(583644,5822),(583877,5516),(584110,4903),(584343,3064),(584576,5210),(584809,6743),(585042,6130),(585276,5211),(585510,4904),(585744,6131),(585978,6437),(586212,5211),(586446,4905),(586680,6438),(586914,5518),(587148,7358),(587382,4905),(587616,6439),(587851,6746),(588086,6439),(588321,5213),(588556,5213),(588791,5213),(589026,4600),(589261,5520),(589496,4907),(589731,4293),(589966,5214),(590201,5521),(590437,6134),(590672,4294)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt147) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert590672 : Span ⟨590672, 9437264704682100, 9441641249598029⟩ ⟨598864, 9567233959815180, 9571634765069950⟩ :=
  span_trace (rows := [(590908,4294),(591144,5521),(591380,4294),(591616,5215),(591852,5215),(592088,4602),(592324,5215),(592560,6136),(592797,6443),(593034,5216),(593271,6750),(593508,6444),(593745,5216),(593982,3989),(594219,5523),(594456,5831),(594693,5831),(594930,5524),(595167,7366),(595405,6752),(595643,4297),(595881,3990),(596119,6753),(596357,5218),(596595,4604),(596833,5832),(597071,6139),(597309,4605),(597547,5526),(597786,6754),(598025,4605),(598264,5526),(598503,5219),(598742,4912),(598864,2149)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt148) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert598864 : Span ⟨598864, 9567233959815180, 9571634765069950⟩ ⟨607056, 9699040054975260, 9703465120571521⟩ :=
  span_trace (rows := [(599103,5834),(599342,4913),(599581,5527),(599820,5834),(600059,5220),(600299,5528),(600539,6449),(600779,4607),(601019,5835),(601259,6450),(601499,5528),(601739,3686),(601979,6450),(602219,5836),(602459,6451),(602699,5837),(602940,5837),(603181,5530),(603422,3994),(603663,5530),(603904,7066),(604145,5530),(604386,5531),(604627,5223),(604868,6760),(605109,4609),(605351,6146),(605593,5224),(605835,4302),(606077,7376),(606319,4917),(606561,4610),(606803,5225),(607045,6454),(607056,307)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt149) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert607056 : Span ⟨607056, 9699040054975260, 9703465120571521⟩ ⟨615248, 9829915946619780, 9834364579409009⟩ :=
  span_trace (rows := [(607298,6455),(607540,5533),(607783,4611),(608026,5840),(608269,4918),(608512,6763),(608755,5533),(608998,6149),(609241,6149),(609484,6149),(609727,6457),(609970,4919),(610213,3997),(610457,5535),(610701,5535),(610945,7688),(611189,5228),(611433,3998),(611677,5843),(611921,4921),(612165,7689),(612409,6766),(612653,3691),(612898,6152),(613143,4306),(613388,7075),(613633,6460),(613878,5537),(614123,4922),(614368,4922),(614613,4922),(614858,7076),(615103,4922),(615248,2153)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt150) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert615248 : Span ⟨615248, 9829915946619780, 9834364579409009⟩ ⟨623440, 9962411030076780, 9966883230061313⟩ :=
  span_trace (rows := [(615494,7077),(615740,5231),(615986,6154),(616232,7077),(616478,5846),(616724,6154),(616970,6462),(617216,6155),(617462,6770),(617708,5847),(617955,5847),(618202,4616),(618449,6463),(618696,4925),(618943,4617),(619190,6464),(619437,4617),(619684,4925),(619931,6157),(620178,4618),(620426,6773),(620674,6465),(620922,5542),(621170,5850),(621418,4926),(621666,5234),(621914,5850),(622162,6466),(622410,5235),(622658,6159),(622907,4619),(623156,4619),(623405,6159),(623440,1231)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt149) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert623440 : Span ⟨623440, 9962411030076780, 9966883230061313⟩ ⟨631632, 10088848007180580, 10093343081204496⟩ :=
  span_trace (rows := [(623689,4928),(623938,6160),(624187,5852),(624436,6160),(624685,6468),(624934,5852),(625183,5545),(625433,5237),(625683,5853),(625933,4621),(626183,4929),(626433,4929),(626683,5546),(626933,6162),(627183,5854),(627433,5546),(627683,5546),(627934,4622),(628185,5547),(628436,6163),(628687,4314),(628938,6163),(629189,4931),(629440,4931),(629691,5856),(629942,7397),(630193,5548),(630445,3699),(630697,5856),(630949,6165),(631201,4624),(631453,5549),(631632,5857)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt150) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert631632 : Span ⟨631632, 10088848007180580, 10093343081204496⟩ ⟨639824, 10217757440275440, 10222275388342306⟩ :=
  span_trace (rows := [(631884,6166),(632136,6474),(632388,7399),(632640,5241),(632893,5241),(633146,5241),(633399,5550),(633652,6167),(633905,4934),(634158,5550),(634411,7401),(634664,6168),(634917,6785),(635170,4626),(635424,7402),(635678,5551),(635932,6169),(636186,5860),(636440,6477),(636694,4627),(636948,6478),(637202,5244),(637456,6170),(637710,6478),(637965,6170),(638220,4628),(638475,4628),(638730,4628),(638985,3702),(639240,5245),(639495,5863),(639750,7406),(639824,308)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt151) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span005 : Span ⟨541520, 8649132100870800, 8653355459122693⟩ ⟨639824, 10217757440275440, 10222275388342306⟩ :=
  (span_trans (span_trans (span_trans cert541520 (span_trans cert549712 cert557904)) (span_trans cert566096 (span_trans cert574288 cert582480))) (span_trans (span_trans cert590672 (span_trans cert598864 cert607056)) (span_trans cert615248 (span_trans cert623440 cert631632))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert639824 : Span ⟨639824, 10217757440275440, 10222275388342306⟩ ⟨648016, 10349146260833160, 10353686389799372⟩ :=
  span_trace (rows := [(640079,6789),(640335,6789),(640591,4320),(640847,5246),(641103,6790),(641359,4629),(641615,5864),(641871,6173),(642127,5556),(642383,5556),(642639,4939),(642896,5247),(643153,6791),(643410,4013),(643667,6483),(643924,5248),(644181,7409),(644438,6175),(644695,6792),(644952,7410),(645209,5866),(645467,4631),(645725,7102),(645983,6176),(646241,5558),(646499,5558),(646757,5250),(647015,6794),(647273,5868),(647531,6795),(647790,7104),(648016,4633)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt152) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert648016 : Span ⟨648016, 10349146260833160, 10353686389799372⟩ ⟨656208, 10479158491091400, 10483720800954972⟩ :=
  span_trace (rows := [(648275,7413),(648534,5251),(648793,4942),(649052,5560),(649311,6487),(649570,6487),(649829,8032),(650088,5561),(650348,4634),(650608,5252),(650868,4634),(651128,5870),(651388,6489),(651648,4635),(651908,7416),(652168,4326),(652428,7107),(652688,7108),(652949,7417),(653210,5254),(653471,3399),(653732,7418),(653993,6800),(654254,7109),(654515,4945),(654776,6800),(655037,7110),(655299,5873),(655561,6492),(655823,4946),(656085,4637),(656208,2164)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt153) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert656208 : Span ⟨656208, 10479158491091400, 10483720800954972⟩ ⟨664400, 10611006175082280, 10615590665845860⟩ :=
  span_trace (rows := [(656470,6492),(656732,5874),(656994,6184),(657256,5256),(657518,6802),(657781,5566),(658044,4638),(658307,6803),(658570,5875),(658833,6185),(659096,7113),(659359,5257),(659622,6185),(659885,6495),(660148,6804),(660412,7114),(660676,6186),(660940,6805),(661204,6805),(661468,4949),(661732,5259),(661996,5878),(662260,5259),(662524,6187),(662789,6497),(663054,6807),(663319,5569),(663584,5879),(663849,5569),(664114,7426),(664379,6189),(664400,309)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt154) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert664400 : Span ⟨664400, 10611006175082280, 10615590665845860⟩ ⟨672592, 10741261006853520, 10745866985367629⟩ :=
  span_trace (rows := [(664665,7427),(664930,5880),(665195,7118),(665461,6499),(665727,6190),(665993,5571),(666259,6500),(666525,4643),(666791,7119),(667057,5262),(667323,5262),(667589,7429),(667856,5882),(668123,6191),(668390,3715),(668657,5572),(668924,6192),(669191,6502),(669458,6192),(669725,5883),(669992,6502),(670259,6193),(670527,6503),(670795,6193),(671063,6193),(671331,6194),(671599,5884),(671867,5265),(672135,8052),(672403,7123),(672592,2787)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt154) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert672592 : Span ⟨672592, 10741261006853520, 10745866985367629⟩ ⟨680784, 10874212181154960, 10878839647423488⟩ :=
  span_trace (rows := [(672861,5885),(673130,7744),(673399,6195),(673668,8364),(673937,4027),(674206,5886),(674475,5576),(674744,5886),(675013,6816),(675283,7436),(675553,5577),(675823,5577),(676093,7436),(676363,5887),(676633,4648),(676903,5887),(677173,7747),(677443,4958),(677713,5888),(677984,4648),(678255,5888),(678526,6198),(678797,8678),(679068,6199),(679339,6199),(679610,6819),(679881,6819),(680152,7440),(680424,7750),(680696,6200),(680784,1550)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt155) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert680784 : Span ⟨680784, 10874212181154960, 10878839647423488⟩ ⟨688976, 11005563571764960, 11010211832638418⟩ :=
  span_trace (rows := [(681056,6510),(681328,5890),(681600,6821),(681872,6201),(682144,5891),(682416,6821),(682688,5891),(682961,4961),(683234,4651),(683507,7442),(683780,5892),(684053,7753),(684326,5272),(684599,7133),(684872,6513),(685145,6823),(685419,5583),(685693,6514),(685967,4963),(686241,8065),(686515,5894),(686789,4963),(687063,7755),(687337,6515),(687611,7756),(687886,6205),(688161,6826),(688436,5895),(688711,5895),(688976,6206)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt156) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert688976 : Span ⟨688976, 11005563571764960, 11010211832638418⟩ ⟨697168, 11137246979874180, 11141916035353047⟩ :=
  span_trace (rows := [(689251,6206),(689526,6516),(689801,5896),(690076,7448),(690352,4965),(690628,6517),(690904,4965),(691180,4966),(691456,6518),(691732,6828),(692008,7449),(692284,6208),(692560,8070),(692837,6208),(693114,5898),(693391,4967),(693668,6830),(693945,7451),(694222,5278),(694499,8072),(694776,5899),(695053,6520),(695331,7452),(695609,6520),(695887,7142),(696165,4968),(696443,6211),(696721,6521),(696999,6521),(697168,4969)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt157) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert697168 : Span ⟨697168, 11137246979874180, 11141916035353047⟩ ⟨705360, 11268612926574960, 11273302776658778⟩ :=
  span_trace (rows := [(697446,6211),(697724,7143),(698003,6212),(698282,4969),(698561,7765),(698840,4038),(699119,5591),(699398,7144),(699677,6523),(699956,4970),(700235,6213),(700515,6524),(700795,6213),(701075,6524),(701355,4971),(701635,9010),(701915,5282),(702195,5593),(702475,8079),(702755,7458),(703036,5904),(703317,6526),(703598,5904),(703879,6215),(704160,7459),(704441,6837),(704722,7459),(705003,8081),(705285,7771),(705360,932)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt158) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert705360 : Span ⟨705360, 11268612926574960, 11273302776658778⟩ ⟨713552, 11402031975222900, 11406741926767450⟩ :=
  span_trace (rows := [(705642,4662),(705924,6217),(706206,7771),(706488,6528),(706770,7150),(707052,6528),(707334,5907),(707616,4663),(707899,8084),(708182,9328),(708465,6218),(708748,6219),(709031,5597),(709314,6219),(709597,6219),(709880,8396),(710163,5597),(710447,6531),(710731,7775),(711015,7775),(711299,6220),(711583,6220),(711867,7154),(712151,6221),(712435,6532),(712719,7154),(713004,6221),(713289,7155),(713552,6222)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt159) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert713552 : Span ⟨713552, 11402031975222900, 11406741926767450⟩ ⟨721744, 11530390356309660, 11535120409307641⟩ :=
  span_trace (rows := [(713837,5600),(714122,5600),(714407,4667),(714692,6222),(714977,7467),(715262,7156),(715548,5912),(715834,7157),(716120,7468),(716406,4979),(716692,7469),(716978,6846),(717264,5913),(717550,6224),(717837,5602),(718124,5291),(718411,6536),(718698,5914),(718985,5914),(719272,7471),(719559,4669),(719846,8405),(720133,5915),(720421,8094),(720709,5604),(720997,7472),(721285,9029),(721573,6227),(721744,4359)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt157) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert721744 : Span ⟨721744, 11530390356309660, 11535120409307641⟩ ⟨729936, 11662739185711680, 11667489340168849⟩ :=
  span_trace (rows := [(722032,5293),(722320,7162),(722608,6850),(722897,5293),(723186,8719),(723475,7785),(723764,5917),(724053,7786),(724342,5917),(724631,8098),(724920,6540),(725209,6852),(725499,5918),(725789,5607),(726079,6541),(726369,6541),(726659,8099),(726949,6230),(727239,6542),(727529,7477),(727820,7166),(728111,5296),(728402,5608),(728693,6231),(728984,9659),(729275,5609),(729566,6855),(729857,7479),(729936,1869)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt158) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert729936 : Span ⟨729936, 11662739185711680, 11667489340168849⟩ ⟨738128, 11793686471515740, 11798456034282894⟩ :=
  span_trace (rows := [(730227,5609),(730519,4986),(730811,7791),(731103,6545),(731395,7792),(731687,5922),(731979,7792),(732271,7792),(732563,5922),(732856,5922),(733149,6546),(733442,7793),(733735,4364),(734028,8729),(734321,6235),(734614,6235),(734907,7482),(735200,8106),(735494,8730),(735788,5300),(736082,7172),(736376,6548),(736670,4989),(736964,6548),(737258,6861),(737552,7484),(737847,7485),(738128,6237)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt159) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span006 : Span ⟨639824, 10217757440275440, 10222275388342306⟩ ⟨738128, 11793686471515740, 11798456034282894⟩ :=
  (span_trans (span_trans (span_trans cert639824 (span_trans cert648016 cert656208)) (span_trans cert664400 (span_trans cert672592 cert680784))) (span_trans (span_trans cert688976 (span_trans cert697168 cert705360)) (span_trans cert713552 (span_trans cert721744 cert729936))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert738128 : Span ⟨738128, 11793686471515740, 11798456034282894⟩ ⟨746320, 11919550909048860, 11924339880118666⟩ :=
  span_trace (rows := [(738423,6861),(738718,5302),(739013,7174),(739308,8422),(739603,8110),(739898,6238),(740193,7174),(740489,5615),(740785,6863),(741081,6551),(741377,5927),(741673,6552),(741969,6864),(742265,7176),(742561,6864),(742858,5928),(743155,6865),(743452,7177),(743749,4681),(744046,6241),(744343,5305),(744640,5929),(744937,6866),(745234,6242),(745532,5618),(745830,6554),(746128,6867),(746320,5618)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt160) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert746320 : Span ⟨746320, 11919550909048860, 11924339880118666⟩ ⟨754512, 12051578811306540, 12056387190687890⟩ :=
  span_trace (rows := [(746618,5930),(746916,6867),(747214,5619),(747512,7180),(747811,6243),(748110,7492),(748409,6244),(748708,7181),(749007,8117),(749306,7805),(749605,5932),(749904,6557),(750203,7806),(750503,4684),(750803,7182),(751103,6245),(751403,9369),(751703,6558),(752003,8120),(752303,8432),(752603,5622),(752904,7184),(753205,6247),(753506,5622),(753807,8121),(754108,6872),(754409,9059),(754512,2186)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt161) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert754512 : Span ⟨754512, 12051578811306540, 12056387190687890⟩ ⟨762704, 12181545986998080, 12186373774688001⟩ :=
  span_trace (rows := [(754813,6248),(755114,7810),(755416,7810),(755718,5936),(756020,5936),(756322,6873),(756624,5624),(756926,6874),(757228,4374),(757530,8124),(757833,6875),(758136,5625),(758439,7812),(758742,7813),(759045,7500),(759348,6250),(759651,8438),(759954,7188),(760257,7189),(760561,8127),(760865,5939),(761169,7189),(761473,9378),(761777,7502),(762081,7190),(762385,5314),(762689,6565),(762704,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt162) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert762704 : Span ⟨762704, 12181545986998080, 12186373774688001⟩ ⟨770896, 12316169032297680, 12321015535155708⟩ :=
  span_trace (rows := [(763009,7191),(763314,6878),(763619,8129),(763924,7504),(764229,7191),(764534,6254),(764839,6566),(765144,8756),(765450,8130),(765756,6254),(766062,7818),(766368,8131),(766674,7506),(766980,7506),(767286,5317),(767592,7507),(767899,7820),(768206,6881),(768513,8133),(768820,6256),(769127,7195),(769434,6882),(769741,7508),(770048,6570),(770356,7509),(770664,8135),(770896,4693)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt163) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert770896 : Span ⟨770896, 12316169032297680, 12321015535155708⟩ ⟨779088, 12446775289689180, 12451640507709520⟩ :=
  span_trace (rows := [(771204,7196),(771512,7822),(771820,6884),(772128,6884),(772436,6571),(772744,7197),(773053,6885),(773362,6259),(773671,7511),(773980,7511),(774289,8763),(774598,5634),(774907,7512),(775216,6573),(775526,5947),(775836,6886),(776146,6574),(776456,6574),(776766,6887),(777076,6887),(777386,8140),(777696,7514),(778007,6262),(778318,7827),(778629,7514),(778940,8767),(779088,3444)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt163) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert779088 : Span ⟨779088, 12446775289689180, 12451640507709520⟩ ⟨787280, 12577048836434280, 12581932769616452⟩ :=
  span_trace (rows := [(779399,6262),(779710,7202),(780021,6576),(780333,6263),(780645,6263),(780957,8143),(781269,7830),(781581,9083),(781893,6890),(782205,9083),(782517,6891),(782830,5011),(783143,7204),(783456,6891),(783769,9085),(784082,5012),(784395,8772),(784708,7832),(785021,6266),(785335,8459),(785649,7833),(785963,7206),(786277,6580),(786591,5953),(786905,6894),(787219,7521),(787280,940)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt164) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert787280 : Span ⟨787280, 12577048836434280, 12581932769616452⟩ ⟨795472, 12709811474702760, 12714713429903174⟩ :=
  span_trace (rows := [(787594,7521),(787909,7834),(788224,7521),(788539,8775),(788854,5641),(789169,9403),(789484,5015),(789799,7836),(790114,6896),(790430,7523),(790746,7523),(791062,8150),(791378,7210),(791694,6270),(792010,6897),(792326,9405),(792642,7524),(792959,7525),(793276,5643),(793593,7211),(793910,8152),(794227,10348),(794544,6585),(794861,5644),(795178,7526),(795472,5958)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt165) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert795472 : Span ⟨795472, 12709811474702760, 12714713429903174⟩ ⟨803664, 12841151081810700, 12846071059027303⟩ :=
  span_trace (rows := [(795790,8154),(796108,7527),(796426,7841),(796744,7214),(797062,10350),(797380,5332),(797698,8155),(798017,6273),(798336,9097),(798655,6587),(798974,6588),(799293,5019),(799612,7529),(799931,7843),(800250,8785),(800570,8157),(800890,8471),(801210,7844),(801530,6589),(801850,7217),(802170,6903),(802490,5648),(802810,8159),(803131,5962),(803452,7218),(803664,5021)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt166) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert803664 : Span ⟨803664, 12841151081810700, 12846071059027303⟩ ⟨811856, 12972156591977880, 12977094591210190⟩ :=
  span_trace (rows := [(803985,6277),(804306,7846),(804627,8474),(804948,7847),(805269,8475),(805591,9417),(805913,6906),(806235,7220),(806557,7220),(806879,5023),(807201,7534),(807523,8163),(807846,5651),(808169,6279),(808492,7849),(808815,7850),(809138,5338),(809461,10048),(809784,6908),(810107,7850),(810431,8793),(810755,7223),(811079,6909),(811403,7537),(811727,7538),(811856,2826)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt167) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert811856 : Span ⟨811856, 12972156591977880, 12977094591210190⟩ ⟨820048, 13101952560315960, 13106908581562232⟩ :=
  span_trace (rows := [(812180,7538),(812504,9423),(812829,6282),(813154,6282),(813479,7853),(813804,6282),(814129,9110),(814454,6911),(814779,7225),(815104,7226),(815430,7226),(815756,8169),(816082,6284),(816408,8169),(816734,6284),(817060,9112),(817386,8170),(817712,5970),(818039,8799),(818366,7542),(818693,5971),(819020,5657),(819347,7857),(819674,10057),(820001,7543),(820048,314)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt165) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert820048 : Span ⟨820048, 13101952560315960, 13106908581562232⟩ ⟨828240, 13238383333461000, 13243356683583625⟩ :=
  span_trace (rows := [(820376,9115),(820704,7544),(821032,7230),(821360,7858),(821688,6916),(822016,8173),(822344,8488),(822672,7859),(823001,9432),(823330,6602),(823659,8174),(823988,8804),(824317,7232),(824646,6289),(824975,8490),(825304,9434),(825634,8176),(825964,7547),(826294,7547),(826624,8491),(826954,8177),(827284,6604),(827614,6919),(827945,8807),(828240,6920)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt166) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert828240 : Span ⟨828240, 13238383333461000, 13243356683583625⟩ ⟨836432, 13367714893188480, 13372705572177216⟩ :=
  span_trace (rows := [(828571,4718),(828902,9122),(829233,7549),(829564,5662),(829895,8494),(830226,5662),(830558,9438),(830890,7865),(831222,7551),(831554,7236),(831886,10068),(832218,7551),(832550,7552),(832883,9755),(833216,7867),(833549,6923),(833882,7238),(834215,6923),(834548,6294),(834881,7868),(835214,6924),(835548,6924),(835882,8183),(836216,8498),(836432,4721)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt166) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span007 : Span ⟨738128, 11793686471515740, 11798456034282894⟩ ⟨836432, 13367714893188480, 13372705572177216⟩ :=
  (span_trans (span_trans (span_trans cert738128 (span_trans cert746320 cert754512)) (span_trans cert762704 (span_trans cert770896 cert779088))) (span_trans (span_trans cert787280 (span_trans cert795472 cert803664)) (span_trans cert811856 (span_trans cert820048 cert828240))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert836432 : Span ⟨836432, 13367714893188480, 13372705572177216⟩ ⟨844624, 13498450769102640, 13503458776959513⟩ :=
  span_trace (rows := [(836766,8184),(837100,7240),(837434,6296),(837768,6925),(838103,7555),(838438,6926),(838773,8815),(839108,7871),(839443,6297),(839778,8186),(840113,7557),(840449,6927),(840785,7872),(841121,8817),(841457,8817),(841793,5353),(842129,7873),(842465,9763),(842801,7873),(843138,7559),(843475,7874),(843812,7874),(844149,6929),(844486,8819),(844624,4410)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt167) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert844624 : Span ⟨844624, 13498450769102640, 13503458776959513⟩ ⟨852816, 13626656657809800, 13631681994531160⟩ :=
  span_trace (rows := [(844961,6930),(845298,7560),(845636,5985),(845974,7560),(846312,6300),(846650,7561),(846988,8821),(847326,9452),(847664,7246),(848003,7877),(848342,5986),(848681,8823),(849020,9138),(849359,7878),(849698,5672),(850037,8824),(850377,9139),(850717,6933),(851057,6618),(851397,9140),(851737,7879),(852077,6619),(852417,8195),(852757,7250),(852816,1576)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt168) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert852816 : Span ⟨852816, 13626656657809800, 13631681994531160⟩ ⟨861008, 13757357876364960, 13762399848807226⟩ :=
  span_trace (rows := [(853157,8196),(853498,6304),(853839,7881),(854180,8827),(854521,7251),(854862,5675),(855203,8197),(855545,8197),(855887,7882),(856229,8198),(856571,9459),(856913,7883),(857255,7883),(857597,8199),(857940,7568),(858283,8830),(858626,6307),(858969,8200),(859312,7569),(859655,7254),(859998,8200),(860341,7885),(860685,8516),(861008,8201)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt169) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert861008 : Span ⟨861008, 13757357876364960, 13762399848807226⟩ ⟨869200, 13891867938674220, 13896926546842887⟩ :=
  span_trace (rows := [(861352,7570),(861696,6940),(862040,9779),(862384,9464),(862728,9149),(863073,7256),(863418,5994),(863763,5994),(864108,10096),(864453,9150),(864798,7573),(865143,7888),(865489,8835),(865835,9467),(866181,8205),(866527,6627),(866873,7574),(867219,7890),(867565,9468),(867912,8206),(868259,7575),(868606,9153),(868953,8838),(869200,5366)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt170) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert869200 : Span ⟨869200, 13891867938674220, 13896926546842887⟩ ⟨877392, 14022530340987300, 14027605584876817⟩ :=
  span_trace (rows := [(869547,8838),(869894,7892),(870241,9155),(870589,7576),(870937,8839),(871285,6630),(871633,5683),(871981,6946),(872329,10103),(872677,9472),(873026,5368),(873375,7262),(873724,8841),(874073,5368),(874422,8842),(874771,8526),(875120,7263),(875470,9474),(875820,10106),(876170,8527),(876520,7896),(876870,8844),(877220,6633),(877392,4422)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt171) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert877392 : Span ⟨877392, 14022530340987300, 14027605584876817⟩ ⟨885584, 14153282852433780, 14158374732044277⟩ :=
  span_trace (rows := [(877742,6317),(878093,8213),(878444,8529),(878795,8529),(879146,8845),(879497,7582),(879848,9162),(880199,8530),(880551,8215),(880903,9163),(881255,9163),(881607,8215),(881959,6004),(882311,8532),(882663,7900),(883016,7584),(883369,8849),(883722,8533),(884075,6953),(884428,8849),(884781,6321),(885134,8218),(885488,8218),(885584,2212)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt171) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert885584 : Span ⟨885584, 14153282852433780, 14158374732044277⟩ ⟨893776, 14284562848884240, 14289671364216478⟩ :=
  span_trace (rows := [(885938,8218),(886292,9167),(886646,9483),(887000,7903),(887354,6955),(887708,9800),(888063,7271),(888418,8536),(888773,8220),(889128,9169),(889483,7904),(889838,6007),(890193,9170),(890549,6008),(890905,8222),(891261,7906),(891617,9803),(891973,9171),(892329,8539),(892685,7907),(893042,7907),(893399,8856),(893756,7275),(893776,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt172) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert893776 : Span ⟨893776, 14284562848884240, 14289671364216478⟩ ⟨901968, 14413955405563560, 14419079863467635⟩ :=
  span_trace (rows := [(894133,7591),(894490,10438),(894847,7908),(895204,7275),(895562,8857),(895920,10439),(896278,5694),(896636,9491),(896994,6327),(897352,9175),(897710,9492),(898069,6961),(898428,9809),(898787,8227),(899146,5696),(899505,8227),(899864,6962),(900223,7911),(900583,7912),(900943,8861),(901303,8862),(901663,8229),(901968,6330)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt173) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert901968 : Span ⟨901968, 14413955405563560, 14419079863467635⟩ ⟨910160, 14550240617800800, 14555381018286656⟩ :=
  span_trace (rows := [(902328,7596),(902688,8863),(903049,7597),(903410,7597),(903771,7597),(904132,7597),(904493,6648),(904854,11080),(905215,10131),(905577,6015),(905939,8865),(906301,8232),(906663,9499),(907025,9499),(907387,8866),(907749,9816),(908112,8233),(908475,7917),(908838,10450),(909201,9501),(909564,10134),(909927,9818),(910160,5067)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt174) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert910160 : Span ⟨910160, 14550240617800800, 14555381018286656⟩ ⟨918352, 14676952081187880, 14682108424241705⟩ :=
  span_trace (rows := [(910524,6651),(910888,7601),(911252,9185),(911616,7285),(911980,10453),(912344,6969),(912708,8236),(913073,9187),(913438,6019),(913803,6019),(914168,5386),(914533,9505),(914898,10139),(915263,8555),(915629,6971),(915995,7921),(916361,9189),(916727,7922),(917093,8239),(917459,8556),(917825,9824),(918192,8874),(918352,4120)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt174) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert918352 : Span ⟨918352, 14676952081187880, 14682108424241705⟩ ⟨926544, 14811216769395420, 14816389055028111⟩ :=
  span_trace (rows := [(918719,7923),(919086,9508),(919453,8874),(919820,6656),(920187,7607),(920555,9826),(920923,7924),(921291,9510),(921659,7608),(922027,8242),(922395,9828),(922763,9194),(923132,6024),(923501,9828),(923870,9195),(924239,9195),(924608,8561),(924977,9830),(925346,10147),(925716,9196),(926086,7611),(926456,9196),(926544,2220)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt175) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert926544 : Span ⟨926544, 14811216769395420, 14816389055028111⟩ ⟨934736, 14940290478371940, 14945478706576008⟩ :=
  span_trace (rows := [(926914,8880),(927284,7294),(927654,7929),(928025,6977),(928396,8246),(928767,8247),(929138,10150),(929509,8881),(929880,9199),(930251,8565),(930623,8248),(930995,7614),(931367,7931),(931739,6662),(932111,9201),(932483,9518),(932855,8566),(933228,8567),(933601,7615),(933974,9202),(934347,8885),(934720,8885),(934736,952)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt173) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span008 : Span ⟨836432, 13367714893188480, 13372705572177216⟩ ⟨934736, 14940290478371940, 14945478706576008⟩ :=
  (span_trans (span_trans (span_trans cert836432 (span_trans cert844624 cert852816)) (span_trans cert861008 (span_trans cert869200 cert877392))) (span_trans (span_trans cert885584 (span_trans cert893776 cert901968)) (span_trans cert910160 (span_trans cert918352 cert926544))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert934736 : Span ⟨934736, 14940290478371940, 14945478706576008⟩ ⟨942928, 15071206572552900, 15076410050183822⟩ :=
  span_trace (rows := [(935109,9837),(935483,7934),(935857,9521),(936231,6347),(936605,8886),(936979,8887),(937353,6982),(937727,8887),(938102,10475),(938477,8253),(938852,6666),(939227,8888),(939602,7619),(939977,8571),(940352,9206),(940728,7937),(941104,9207),(941480,9842),(941856,9525),(942232,9843),(942608,7938),(942928,7621)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt174) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert942928 : Span ⟨942928, 15071206572552900, 15076410050183822⟩ ⟨951120, 15200665671361500, 15205884398417174⟩ :=
  span_trace (rows := [(943305,9209),(943682,7939),(944059,9209),(944436,8257),(944813,9527),(945190,6669),(945568,7622),(945946,9846),(946324,7623),(946702,8258),(947080,8576),(947458,8576),(947836,8259),(948215,8894),(948594,8895),(948973,6671),(949352,7307),(949731,9849),(950110,9531),(950490,8896),(950870,10167),(951120,6990)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt175) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert951120 : Span ⟨951120, 15200665671361500, 15205884398417174⟩ ⟨959312, 15326457328440720, 15331691304915855⟩ :=
  span_trace (rows := [(951500,8261),(951880,6990),(952260,9533),(952640,7626),(953021,10169),(953402,7627),(953783,8263),(954164,8263),(954545,9534),(954926,8263),(955307,9217),(955689,7628),(956071,10171),(956453,7946),(956835,5403),(957217,9854),(957599,7629),(957982,8265),(958365,9219),(958748,9537),(959131,7630),(959312,4451)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt175) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert959312 : Span ⟨959312, 15326457328440720, 15331691304915855⟩ ⟨967504, 15458498400494820, 15463747626398432⟩ :=
  span_trace (rows := [(959695,8902),(960078,9220),(960462,7313),(960846,8903),(961230,10811),(961614,8267),(961998,12084),(962382,6996),(962766,9858),(963151,8268),(963536,9541),(963921,10495),(964306,8269),(964691,8269),(965076,8906),(965462,10496),(965848,7952),(966234,7952),(966620,10497),(967006,7953),(967392,6680),(967504,2863)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt176) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert967504 : Span ⟨967504, 15458498400494820, 15463747626398432⟩ ⟨975696, 15592606437439680, 15597870912774751⟩ :=
  span_trace (rows := [(967891,8589),(968278,10181),(968665,9544),(969052,7954),(969439,8590),(969826,9545),(970213,8273),(970601,8909),(970989,10183),(971377,10501),(971765,9228),(972153,10183),(972541,9547),(972930,7956),(973319,8593),(973708,7957),(974097,7320),(974486,10185),(974875,10504),(975264,9867),(975654,8913),(975696,955)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt177) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert975696 : Span ⟨975696, 15592606437439680, 15597870912774751⟩ ⟨983888, 15717969729561660, 15723248761168393⟩ :=
  span_trace (rows := [(976086,7958),(976476,8913),(976866,8595),(977256,7640),(977646,7641),(978037,7959),(978428,11143),(978819,8278),(979210,9552),(979601,9234),(979992,6050),(980383,7324),(980775,9235),(981167,9235),(981559,9554),(981951,8917),(982343,9554),(982735,7006),(983128,8599),(983521,10511),(983888,7963)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt178) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert983888 : Span ⟨983888, 15717969729561660, 15723248761168393⟩ ⟨992080, 15847824615410040, 15853118203294915⟩ :=
  span_trace (rows := [(984281,7007),(984674,10511),(985067,8600),(985461,8282),(985855,9557),(986249,10194),(986643,9557),(987037,9876),(987431,7965),(987825,7646),(988220,8921),(988615,9240),(989010,7966),(989405,7966),(989800,8922),(990195,9878),(990591,10197),(990987,8285),(991383,9242),(991779,9880),(992080,7649)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt178) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert992080 : Span ⟨992080, 15847824615410040, 15853118203294915⟩ ⟨1000272, 15977757826889760, 15983065971052890⟩ :=
  span_trace (rows := [(992476,8924),(992872,7968),(993269,9243),(993666,7331),(994063,8925),(994460,10519),(994857,9244),(995254,8288),(995652,10201),(996050,8607),(996448,9245),(996846,7651),(997244,11796),(997642,9884),(998041,9884),(998440,8928),(998839,8928),(999238,9885),(999637,8291),(1000036,7653),(1000272,6059)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt179) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1000272 : Span ⟨1000272, 15977757826889760, 15983065971052890⟩ ⟨1008464, 16113736668073440, 16119059368523547⟩ :=
  span_trace (rows := [(1000672,10205),(1001072,8929),(1001472,10843),(1001872,8930),(1002272,9568),(1002672,9887),(1003073,10845),(1003474,9888),(1003875,8293),(1004276,8612),(1004677,9251),(1005078,7975),(1005480,10527),(1005882,7656),(1006284,11166),(1006686,10209),(1007088,8933),(1007490,9253),(1007892,11167),(1008295,9253),(1008464,4786)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt180) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1008464 : Span ⟨1008464, 16113736668073440, 16119059368523547⟩ ⟨1016656, 16245593362977660, 16250930619708797⟩ :=
  span_trace (rows := [(1008867,9892),(1009270,9892),(1009673,11169),(1010076,7340),(1010480,7978),(1010884,9255),(1011288,10213),(1011692,8617),(1012096,8936),(1012500,11171),(1012905,10852),(1013310,7660),(1013715,8938),(1014120,8619),(1014525,10534),(1014930,8938),(1015335,7981),(1015741,11174),(1016147,10216),(1016553,7981),(1016656,2873)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt181) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1016656 : Span ⟨1016656, 16245593362977660, 16250930619708797⟩ ⟨1024848, 16376418654878040, 16381770467888719⟩ :=
  span_trace (rows := [(1017062,9578),(1017468,9898),(1017874,9259),(1018281,7025),(1018688,8302),(1019095,11176),(1019502,9580),(1019909,11177),(1020316,8622),(1020724,8942),(1021132,12136),(1021540,10220),(1021948,8623),(1022356,8943),(1022764,9902),(1023173,9263),(1023582,10860),(1023991,7347),(1024400,8625),(1024809,8625),(1024848,638)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt181) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1024848 : Span ⟨1024848, 16376418654878040, 16381770467888719⟩ ⟨1033040, 16507320192968220, 16512685869111370⟩ :=
  span_trace (rows := [(1025257,11501),(1025667,10862),(1026077,9265),(1026487,9904),(1026897,8307),(1027307,9905),(1027717,8946),(1028128,10225),(1028539,8627),(1028950,8628),(1029361,10545),(1029772,9906),(1030183,10226),(1030595,7989),(1031007,9907),(1031419,7351),(1031831,10227),(1032243,6073),(1032655,10548),(1033040,9909)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt182) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span009 : Span ⟨934736, 14940290478371940, 14945478706576008⟩ ⟨1033040, 16507320192968220, 16512685869111370⟩ :=
  (span_trans (span_trans (span_trans cert934736 (span_trans cert942928 cert951120)) (span_trans cert959312 (span_trans cert967504 cert975696))) (span_trans (span_trans cert983888 (span_trans cert992080 cert1000272)) (span_trans cert1008464 (span_trans cert1016656 cert1024848))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1033040 : Span ⟨1033040, 16507320192968220, 16512685869111370⟩ ⟨1041232, 16636967134662600, 16642346673936411⟩ :=
  span_trace (rows := [(1033453,10548),(1033866,10549),(1034279,8631),(1034692,9590),(1035105,9590),(1035519,9910),(1035933,7992),(1036347,11510),(1036761,9272),(1037175,8952),(1037589,8633),(1038004,9273),(1038419,9912),(1038834,10552),(1039249,7674),(1039664,8314),(1040079,8315),(1040495,9594),(1040911,10554),(1041232,7676)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1041232 : Span ⟨1041232, 16636967134662600, 16642346673936411⟩ ⟨1049424, 16767574085201280, 16772967487607137⟩ :=
  span_trace (rows := [(1041648,10234),(1042064,9275),(1042480,10235),(1042896,8636),(1043313,9596),(1043730,8636),(1044147,10236),(1044564,11196),(1044981,10237),(1045398,10557),(1045816,9598),(1046234,7998),(1046652,8318),(1047070,8958),(1047488,10879),(1047906,10239),(1048325,9279),(1048744,8959),(1049163,10560),(1049424,4800)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1049424 : Span ⟨1049424, 16767574085201280, 16772967487607137⟩ ⟨1057616, 16894927402877040, 16900334668410249⟩ :=
  span_trace (rows := [(1049843,11520),(1050262,9600),(1050682,7360),(1051102,9601),(1051522,8321),(1051942,10242),(1052362,10242),(1052782,8322),(1053203,9282),(1053624,10243),(1054045,8323),(1054466,10884),(1054887,8643),(1055308,8643),(1055730,8644),(1056152,11205),(1056574,10565),(1056996,8965),(1057418,8965),(1057616,4162)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt181) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1057616 : Span ⟨1057616, 16894927402877040, 16900334668410249⟩ ⟨1065808, 17023905457542720, 17029326586205625⟩ :=
  span_trace (rows := [(1058039,9285),(1058462,10246),(1058885,11207),(1059308,10247),(1059731,8646),(1060154,9287),(1060578,11849),(1061002,6725),(1061426,9288),(1061850,10249),(1062274,7366),(1062698,8007),(1063123,10570),(1063548,10250),(1063973,12492),(1064398,9610),(1064823,9290),(1065248,9610),(1065674,8649),(1065808,3203)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt182) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1065808 : Span ⟨1065808, 17023905457542720, 17029326586205625⟩ ⟨1074000, 17154731442590280, 17160166434385547⟩ :=
  span_trace (rows := [(1066234,9291),(1066660,10252),(1067086,10252),(1067512,8971),(1067939,10894),(1068366,9292),(1068793,10894),(1069220,9933),(1069647,10895),(1070074,9613),(1070502,11857),(1070930,8332),(1071358,10255),(1071786,10256),(1072214,8653),(1072642,8333),(1073071,9295),(1073500,10577),(1073929,9936),(1074000,961)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1074000 : Span ⟨1074000, 17154731442590280, 17160166434385547⟩ ⟨1082192, 17290299247496220, 17295748102430690⟩ :=
  span_trace (rows := [(1074429,9616),(1074858,9617),(1075287,12823),(1075717,12182),(1076147,10259),(1076577,9938),(1077007,8656),(1077437,8336),(1077867,9939),(1078298,8977),(1078729,8016),(1079160,11864),(1079591,9620),(1080022,11544),(1080454,12186),(1080886,10582),(1081318,11224),(1081750,8659),(1082182,11225),(1082192,320)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1082192 : Span ⟨1082192, 17290299247496220, 17295748102430690⟩ ⟨1090384, 17415042172892100, 17420504197802975⟩ :=
  span_trace (rows := [(1082624,9621),(1083057,7697),(1083490,11547),(1083923,9622),(1084356,8660),(1084789,10585),(1085222,10586),(1085656,7057),(1086090,9624),(1086524,12511),(1086958,9624),(1087392,8020),(1087826,10587),(1088261,9946),(1088696,11551),(1089131,8984),(1089566,8984),(1090001,6738),(1090384,8022)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt184) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1090384 : Span ⟨1090384, 17415042172892100, 17420504197802975⟩ ⟨1098576, 17551646232832140, 17557121427736532⟩ :=
  span_trace (rows := [(1090820,9948),(1091256,13157),(1091692,12516),(1092128,8986),(1092564,10591),(1093001,10270),(1093438,10912),(1093875,11234),(1094312,10592),(1094749,11876),(1095186,10271),(1095624,10593),(1096062,9951),(1096500,9630),(1096938,9310),(1097376,10273),(1097814,9952),(1098253,10274),(1098576,6742)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt185) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1098576 : Span ⟨1098576, 17551646232832140, 17557121427736532⟩ ⟨1106768, 17684539182770460, 17690027547663015⟩ :=
  span_trace (rows := [(1099015,7063),(1099454,10274),(1099893,12843),(1100332,10596),(1100772,8349),(1101212,9633),(1101652,11239),(1102092,9955),(1102532,10919),(1102973,11240),(1103414,9635),(1103855,9635),(1104296,10278),(1104737,10278),(1105178,11563),(1105620,11563),(1106062,9315),(1106504,11564),(1106768,5782)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt185) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1106768 : Span ⟨1106768, 17684539182770460, 17690027547663015⟩ ⟨1114960, 17819283528826560, 17824785063709949⟩ :=
  span_trace (rows := [(1107210,10922),(1107652,8995),(1108095,10601),(1108538,11244),(1108981,11887),(1109424,10281),(1109867,9317),(1110310,9639),(1110754,10925),(1111198,12532),(1111642,10282),(1112086,10283),(1112530,11247),(1112975,11890),(1113420,9962),(1113865,8998),(1114310,10284),(1114755,10285),(1114960,4821)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt186) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1114960 : Span ⟨1114960, 17819283528826560, 17824785063709949⟩ ⟨1123152, 17945408589699360, 17950923294561148⟩ :=
  span_trace (rows := [(1115405,9964),(1115851,12214),(1116297,8036),(1116743,9964),(1117189,9965),(1117635,10286),(1118082,12859),(1118529,9001),(1118976,10609),(1119423,8037),(1119870,9323),(1120317,8681),(1120765,12861),(1121213,12218),(1121661,9324),(1122109,8682),(1122557,9968),(1123006,8039),(1123152,1929)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1123152 : Span ⟨1123152, 17945408589699360, 17950923294561148⟩ ⟨1131344, 18078955870575600, 18084483745426495⟩ :=
  span_trace (rows := [(1123601,11898),(1124050,10934),(1124499,9969),(1124948,9005),(1125397,11578),(1125847,9970),(1126297,8362),(1126747,11257),(1127197,10614),(1127647,12223),(1128098,8685),(1128549,10615),(1129000,13511),(1129451,9651),(1129902,11581),(1130353,9008),(1130805,10295),(1131257,10617),(1131344,2895)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt188) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span010 : Span ⟨1033040, 16507320192968220, 16512685869111370⟩ ⟨1131344, 18078955870575600, 18084483745426495⟩ :=
  (span_trans (span_trans (span_trans cert1033040 (span_trans cert1041232 cert1049424)) (span_trans cert1057616 (span_trans cert1065808 cert1074000))) (span_trans (span_trans cert1082192 (span_trans cert1090384 cert1098576)) (span_trans cert1106768 (span_trans cert1114960 cert1123152))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1131344 : Span ⟨1131344, 18078955870575600, 18084483745426495⟩ ⟨1139536, 18210120111447000, 18215661156283564⟩ :=
  span_trace (rows := [(1131796,10296),(1132248,9652),(1132700,12227),(1133153,9975),(1133606,10619),(1134059,11906),(1134512,10298),(1134965,9976),(1135418,11907),(1135872,9333),(1136326,10942),(1136780,11265),(1137234,10299),(1137688,9012),(1138143,10622),(1138598,8369),(1139053,11266),(1139508,10301),(1139536,965)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt188) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1139536 : Span ⟨1139536, 18210120111447000, 18215661156283564⟩ ⟨1147728, 18339567426753540, 18345120948426115⟩ :=
  span_trace (rows := [(1139991,9979),(1140446,9979),(1140902,9014),(1141358,13522),(1141814,9014),(1142270,10303),(1142726,9015),(1143183,12235),(1143640,9015),(1144097,8694),(1144554,12236),(1145011,10626),(1145469,10949),(1145927,9339),(1146385,7407),(1146843,12560),(1147301,12560),(1147728,10306)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1147728 : Span ⟨1147728, 18339567426753540, 18345120948426115⟩ ⟨1155920, 18468188510621520, 18473754509128914⟩ :=
  span_trace (rows := [(1148187,8052),(1148646,8374),(1149105,11273),(1149564,10629),(1150023,10630),(1150483,10630),(1150943,12885),(1151403,11919),(1151863,10309),(1152323,9987),(1152783,9665),(1153244,11921),(1153705,10632),(1154166,8377),(1154627,11922),(1155088,9344),(1155550,9667),(1155920,9345)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt190) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1155920 : Span ⟨1155920, 18468188510621520, 18473754509128914⟩ ⟨1164112, 18607822316885340, 18613400792243441⟩ :=
  span_trace (rows := [(1156382,13212),(1156844,11279),(1157306,11279),(1157768,10957),(1158231,9668),(1158694,13214),(1159157,10636),(1159620,9991),(1160083,9347),(1160547,11926),(1161011,9992),(1161475,11282),(1161939,12249),(1162403,9671),(1162867,13217),(1163332,14185),(1163797,12251),(1164112,7093)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt190) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1164112 : Span ⟨1164112, 18607822316885340, 18613400792243441⟩ ⟨1172304, 18737021485501440, 18742612437695194⟩ :=
  span_trace (rows := [(1164577,9027),(1165042,10962),(1165508,11285),(1165974,10963),(1166440,9351),(1166906,11931),(1167372,10319),(1167838,11286),(1168305,9674),(1168772,10320),(1169239,10965),(1169706,11933),(1170173,10965),(1170641,10321),(1171109,10966),(1171577,9999),(1172045,11612),(1172304,4516)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt191) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1172304 : Span ⟨1172304, 18737021485501440, 18742612437695194⟩ ⟨1180496, 18871205768636100, 18876809197672699⟩ :=
  span_trace (rows := [(1172772,10645),(1173241,10968),(1173710,9032),(1174179,10323),(1174648,11936),(1175117,11291),(1175587,9679),(1176057,12583),(1176527,10002),(1176997,10970),(1177467,10648),(1177937,11939),(1178408,12584),(1178879,10649),(1179350,12585),(1179821,9681),(1180292,13554),(1180496,4518)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt192) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1180496 : Span ⟨1180496, 18871205768636100, 18876809197672699⟩ ⟨1188688, 19006126174075920, 19011742079956426⟩ :=
  span_trace (rows := [(1180968,13232),(1181440,10327),(1181912,10973),(1182384,9360),(1182856,11942),(1183329,11620),(1183802,11297),(1184275,11298),(1184748,11621),(1185221,10007),(1185695,12590),(1186169,12267),(1186643,8071),(1187117,10008),(1187591,12269),(1188066,13238),(1188541,10332),(1188688,4197)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt192) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1188688 : Span ⟨1188688, 19006126174075920, 19011742079956426⟩ ⟨1196880, 19136411504323080, 19142039887040806⟩ :=
  span_trace (rows := [(1189163,10655),(1189638,10978),(1190113,10979),(1190589,9364),(1191065,11625),(1191541,10980),(1192017,11626),(1192493,12272),(1192969,10981),(1193446,10012),(1193923,12596),(1194400,10013),(1194877,11305),(1195354,10659),(1195832,10659),(1196310,10014),(1196788,10337),(1196880,2907)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt190) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1196880 : Span ⟨1196880, 19136411504323080, 19142039887040806⟩ ⟨1205072, 19262953146651060, 19268594006200605⟩ :=
  span_trace (rows := [(1197358,12599),(1197836,9368),(1198315,11630),(1198794,10015),(1199273,9692),(1199752,12601),(1200231,10016),(1200711,10986),(1201191,12279),(1201671,9371),(1202151,10987),(1202631,11633),(1203112,9048),(1203593,10664),(1204074,12281),(1204555,10019),(1205036,9049),(1205072,323)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt191) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1205072 : Span ⟨1205072, 19262953146651060, 19268594006200605⟩ ⟨1213264, 19393813789057620, 19399466432298034⟩ :=
  span_trace (rows := [(1205554,10342),(1206036,10989),(1206518,11636),(1207000,10343),(1207482,12283),(1207964,8081),(1208447,11314),(1208930,9051),(1209413,10991),(1209896,11638),(1210379,10022),(1210863,11639),(1211347,11639),(1211831,13903),(1212315,10347),(1212799,11640),(1213264,12934)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt191) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1213264 : Span ⟨1213264, 19393813789057620, 19399466432298034⟩ ⟨1221456, 19524961394396700, 19530625821328397⟩ :=
  span_trace (rows := [(1213749,10671),(1214234,12288),(1214719,12288),(1215204,10672),(1215690,12289),(1216176,9055),(1216662,10349),(1217148,14878),(1217634,10673),(1218121,10673),(1218608,11321),(1219095,10027),(1219582,10351),(1220069,15527),(1220557,8087),(1221045,10999),(1221456,9058)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt192) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1221456 : Span ⟨1221456, 19524961394396700, 19530625821328397⟩ ⟨1229648, 19655499030217380, 19661175240839480⟩ :=
  span_trace (rows := [(1221944,11323),(1222432,9382),(1222920,12294),(1223409,11000),(1223898,10677),(1224387,11972),(1224876,9060),(1225365,12943),(1225855,10678),(1226345,12944),(1226835,12944),(1227325,9385),(1227815,8414),(1228306,12298),(1228797,11651),(1229288,12299),(1229648,9062)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt193) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span011 : Span ⟨1131344, 18078955870575600, 18084483745426495⟩ ⟨1229648, 19655499030217380, 19661175240839480⟩ :=
  (span_trans (span_trans (span_trans cert1131344 (span_trans cert1139536 cert1147728)) (span_trans cert1155920 (span_trans cert1164112 cert1172304))) (span_trans (span_trans cert1180496 (span_trans cert1188688 cert1196880)) (span_trans cert1205072 (span_trans cert1213264 cert1221456))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1229648 : Span ⟨1229648, 19655499030217380, 19661175240839480⟩ ⟨1237840, 19779817056391920, 19785505050695450⟩ :=
  span_trace (rows := [(1230139,9063),(1230631,12300),(1231123,9711),(1231615,14566),(1232107,11330),(1232599,9711),(1233092,9712),(1233585,11331),(1234078,9712),(1234571,9389),(1235064,10684),(1235558,12627),(1236052,9713),(1236546,9066),(1237040,11333),(1237534,13600),(1237840,5505)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt193) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1237840 : Span ⟨1237840, 19779817056391920, 19785505050695450⟩ ⟨1246032, 19910253492724320, 19915953270718107⟩ :=
  span_trace (rows := [(1238335,12305),(1238830,12306),(1239325,10687),(1239820,12630),(1240315,11983),(1240811,11011),(1241307,9716),(1241803,11984),(1242299,12308),(1242795,8745),(1243292,10689),(1243789,11985),(1244286,13929),(1244783,11986),(1245280,10366),(1245778,9719),(1246032,5831)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt194) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1246032 : Span ⟨1246032, 19910253492724320, 19915953270718107⟩ ⟨1254224, 20042997416018940, 20048708977706313⟩ :=
  span_trace (rows := [(1246530,15551),(1247028,10691),(1247526,11340),(1248025,12960),(1248524,11988),(1249023,11665),(1249522,13609),(1250021,11665),(1250521,11666),(1251021,10370),(1251521,8750),(1252021,11991),(1252521,11991),(1253022,10371),(1253523,9723),(1254024,11020),(1254224,6158)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt194) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1254224 : Span ⟨1254224, 20042997416018940, 20048708977706313⟩ ⟨1262416, 20176028302246080, 20181751647627453⟩ :=
  span_trace (rows := [(1254725,12317),(1255226,13290),(1255728,11669),(1256230,10049),(1256732,10373),(1257234,13939),(1257736,12319),(1258239,11995),(1258742,13292),(1259245,13617),(1259748,10375),(1260251,10051),(1260755,12321),(1261259,11024),(1261763,11025),(1262267,11025),(1262416,3242)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt195) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1262416 : Span ⟨1262416, 20176028302246080, 20181751647627453⟩ ⟨1270608, 20311370141171340, 20317105270250047⟩ :=
  span_trace (rows := [(1262920,12971),(1263425,12647),(1263930,10702),(1264435,10378),(1264940,12324),(1265445,12000),(1265951,13298),(1266457,14271),(1266963,13298),(1267469,9731),(1267975,12002),(1268482,11678),(1268989,11029),(1269496,12976),(1270003,10056),(1270511,12328),(1270608,3568)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt196) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1270608 : Span ⟨1270608, 20311370141171340, 20317105270250047⟩ ⟨1278800, 20439799916417640, 20445546829183709⟩ :=
  span_trace (rows := [(1271116,11355),(1271624,13302),(1272132,11355),(1272640,12005),(1273149,12005),(1273658,12005),(1274167,12006),(1274676,9735),(1275185,8761),(1275695,11033),(1276205,13954),(1276715,10385),(1277225,12332),(1277735,10061),(1278246,11684),(1278757,12009),(1278800,1298)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt196) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1278800 : Span ⟨1278800, 20439799916417640, 20445546829183709⟩ ⟨1286992, 20572115474755020, 20577873478066876⟩ :=
  span_trace (rows := [(1279311,11685),(1279822,12659),(1280333,11685),(1280845,10712),(1281357,11037),(1281869,12660),(1282381,12336),(1282893,12986),(1283406,11687),(1283919,11038),(1284432,10389),(1284945,12013),(1285458,12663),(1285972,12988),(1286486,10715),(1286992,13638)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt197) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1286992 : Span ⟨1286992, 20572115474755020, 20577873478066876⟩ ⟨1295184, 20700887664708240, 20706656758560771⟩ :=
  span_trace (rows := [(1287506,12015),(1288021,13963),(1288536,11366),(1289051,14289),(1289566,10717),(1290081,11692),(1290597,12017),(1291113,9743),(1291629,12017),(1292145,10394),(1292661,12993),(1293178,10069),(1293695,12019),(1294212,12669),(1294729,11045),(1295184,8771)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt198) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1295184 : Span ⟨1295184, 20700887664708240, 20706656758560771⟩ ⟨1303376, 20832646625860080, 20838426810257595⟩ :=
  span_trace (rows := [(1295702,12670),(1296220,12020),(1296738,12346),(1297256,12671),(1297774,13971),(1298293,9747),(1298812,9423),(1299331,12347),(1299850,11698),(1300369,12673),(1300889,11374),(1301409,12674),(1301929,12674),(1302449,13000),(1302969,9425),(1303376,11375)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt198) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1303376 : Span ⟨1303376, 20832646625860080, 20838426810257595⟩ ⟨1311568, 20964240617983080, 20970031892925341⟩ :=
  span_trace (rows := [(1303897,13001),(1304418,12351),(1304939,10076),(1305460,10726),(1305982,11702),(1306504,13978),(1307026,11052),(1307548,12353),(1308071,10403),(1308594,12354),(1309117,11704),(1309640,11379),(1310163,14631),(1310687,12680),(1311211,11380),(1311568,10080)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt199) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1311568 : Span ⟨1311568, 20964240617983080, 20970031892925341⟩ ⟨1319760, 21092510276230800, 21098312641713011⟩ :=
  span_trace (rows := [(1312092,10405),(1312616,12682),(1313141,11056),(1313666,10731),(1314191,13333),(1314716,10732),(1315241,10407),(1315767,12684),(1316293,11383),(1316819,13010),(1317345,12359),(1317871,13010),(1318398,11710),(1318925,13011),(1319452,12686),(1319760,5855)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt199) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1319760 : Span ⟨1319760, 21092510276230800, 21098312641713011⟩ ⟨1327952, 21223990592216280, 21229804048243073⟩ :=
  span_trace (rows := [(1320287,11385),(1320815,9759),(1321343,12687),(1321871,14965),(1322399,14640),(1322927,13990),(1323456,12689),(1323985,11713),(1324514,11388),(1325043,12365),(1325573,11389),(1326103,11714),(1326633,13016),(1327163,13342),(1327693,9437),(1327952,5207)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt200) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span012 : Span ⟨1229648, 19655499030217380, 19661175240839480⟩ ⟨1327952, 21223990592216280, 21229804048243073⟩ :=
  (span_trans (span_trans (span_trans cert1229648 (span_trans cert1237840 cert1246032)) (span_trans cert1254224 (span_trans cert1262416 cert1270608))) (span_trans (span_trans cert1278800 (span_trans cert1286992 cert1295184)) (span_trans cert1303376 (span_trans cert1311568 cert1319760))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1327952 : Span ⟨1327952, 21223990592216280, 21229804048243073⟩ ⟨1336144, 21352597119993480, 21358421666560709⟩ :=
  span_trace (rows := [(1328483,12367),(1329014,13344),(1329545,11391),(1330076,11717),(1330608,11717),(1331140,10741),(1331672,14322),(1332204,11067),(1332736,13021),(1333269,12370),(1333802,12370),(1334335,11068),(1334868,12697),(1335401,10418),(1335935,10744),(1336144,6186)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt201) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1336144 : Span ⟨1336144, 21352597119993480, 21358421666560709⟩ ⟨1344336, 21486676737903960, 21492512375019521⟩ :=
  span_trace (rows := [(1336678,14651),(1337212,10419),(1337746,13675),(1338281,10094),(1338816,14979),(1339351,12048),(1339886,12374),(1340421,14003),(1340957,12701),(1341493,12050),(1342029,11724),(1342565,14330),(1343102,13354),(1343639,11725),(1344176,13029),(1344336,2280)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt201) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1344336 : Span ⟨1344336, 21486676737903960, 21492512375019521⟩ ⟨1352528, 21614267111915280, 21620113839569811⟩ :=
  span_trace (rows := [(1344873,13029),(1345410,10749),(1345948,12378),(1346486,12053),(1347024,12379),(1347562,11402),(1348101,11728),(1348640,13358),(1349179,11729),(1349718,9123),(1350257,11404),(1350797,14011),(1351337,14663),(1351877,10753),(1352417,13034),(1352528,2281)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt199) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1352528 : Span ⟨1352528, 21614267111915280, 21620113839569811⟩ ⟨1360720, 21744848416008300, 21750706234206116⟩ :=
  span_trace (rows := [(1353069,12709),(1353610,11080),(1354151,13035),(1354692,12384),(1355233,10429),(1355775,14992),(1356317,14341),(1356859,13689),(1357401,9452),(1357943,11734),(1358486,14668),(1359029,12387),(1359572,11083),(1360115,12388),(1360659,13040),(1360720,978)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt200) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1360720 : Span ⟨1360720, 21744848416008300, 21750706234206116⟩ ⟨1368912, 21876840967759800, 21882709876502937⟩ :=
  span_trace (rows := [(1361264,13366),(1361808,12063),(1362352,12715),(1362896,12063),(1363441,14020),(1363986,12390),(1364531,13695),(1365076,11086),(1365622,13043),(1366168,10435),(1366714,13370),(1367260,13044),(1367806,11740),(1368353,14676),(1368900,12067),(1368912,652)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt200) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1368912 : Span ⟨1368912, 21876840967759800, 21882709876502937⟩ ⟨1377104, 22006177379517540, 22012056685654985⟩ :=
  span_trace (rows := [(1369459,13046),(1370006,11089),(1370554,13699),(1371102,12395),(1371650,12395),(1372198,11743),(1372746,11417),(1373295,13048),(1373844,12070),(1374393,12070),(1374942,13376),(1375491,12724),(1376041,13703),(1376591,13377),(1377104,10441)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt201) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1377104 : Span ⟨1377104, 22006177379517540, 22012056685654985⟩ ⟨1385296, 22139185391887740, 22145075095424790⟩ :=
  span_trace (rows := [(1377654,13704),(1378205,15988),(1378756,12726),(1379307,14031),(1379858,12726),(1380409,13380),(1380961,12727),(1381513,15012),(1382065,12402),(1382617,11096),(1383170,10118),(1383723,10444),(1384276,14035),(1384829,10445),(1385296,13056)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt201) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1385296 : Span ⟨1385296, 22139185391887740, 22145075095424790⟩ ⟨1393488, 22268628548311200, 22274528649242712⟩ :=
  span_trace (rows := [(1385850,13710),(1386404,14363),(1386958,12731),(1387512,11426),(1388067,13058),(1388622,11753),(1389177,11427),(1389732,13712),(1390287,12080),(1390843,14366),(1391399,13060),(1391955,12081),(1392511,10775),(1393068,12082),(1393488,10123)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt202) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1393488 : Span ⟨1393488, 22268628548311200, 22274528649242712⟩ ⟨1401680, 22406502453885000, 22412412952223137⟩ :=
  span_trace (rows := [(1394045,15675),(1394602,11756),(1395159,12736),(1395717,13390),(1396275,14697),(1396833,13717),(1397391,15024),(1397949,11758),(1398508,16658),(1399067,13392),(1399626,16333),(1400185,12740),(1400745,10780),(1401305,12414),(1401680,7840)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt203) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1401680 : Span ⟨1401680, 22406502453885000, 22412412952223137⟩ ⟨1409872, 22534469899962240, 22540390795692710⟩ :=
  span_trace (rows := [(1402240,12414),(1402800,12088),(1403361,11108),(1403922,15029),(1404483,11109),(1405044,13070),(1405606,13070),(1406168,11110),(1406730,11764),(1407292,13725),(1407854,14705),(1408417,11438),(1408980,12418),(1409543,14053),(1409872,7517)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt203) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1409872 : Span ⟨1409872, 22534469899962240, 22540390795692710⟩ ⟨1418064, 22661355343291500, 22667286636412742⟩ :=
  span_trace (rows := [(1410435,12746),(1410999,13727),(1411563,11766),(1412127,13728),(1412691,15363),(1413256,14709),(1413821,11768),(1414386,10787),(1414951,9807),(1415516,12423),(1416082,12750),(1416648,11115),(1417214,10789),(1417780,15367),(1418064,6212)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt204) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1418064 : Span ⟨1418064, 22661355343291500, 22667286636412742⟩ ⟨1426256, 22792600682382960, 22798542372901264⟩ :=
  span_trace (rows := [(1418631,12097),(1419198,10790),(1419765,14060),(1420332,13080),(1420900,12426),(1421468,12753),(1422036,13735),(1422604,11773),(1423173,11446),(1423742,16025),(1424311,11447),(1424880,15699),(1425449,12429),(1426019,13410),(1426256,8177)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt204) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span013 : Span ⟨1327952, 21223990592216280, 21229804048243073⟩ ⟨1426256, 22792600682382960, 22798542372901264⟩ :=
  (span_trans (span_trans (span_trans cert1327952 (span_trans cert1336144 cert1344336)) (span_trans cert1352528 (span_trans cert1360720 cert1368912))) (span_trans (span_trans cert1377104 (span_trans cert1385296 cert1393488)) (span_trans cert1401680 (span_trans cert1409872 cert1418064))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1426256 : Span ⟨1426256, 22792600682382960, 22798542372901264⟩ ⟨1434448, 22925939325958020, 22931891413876406⟩ :=
  span_trace (rows := [(1426826,14065),(1427396,12757),(1427966,14066),(1428537,10468),(1429108,13739),(1429679,13740),(1430250,13086),(1430822,12105),(1431394,16031),(1431966,13741),(1432538,12760),(1433111,14397),(1433684,13088),(1434257,14070),(1434448,4254)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt205) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1434448 : Span ⟨1434448, 22925939325958020, 22931891413876406⟩ ⟨1442640, 23058649285040820, 23064611770358381⟩ :=
  span_trace (rows := [(1435021,14725),(1435595,15380),(1436169,12435),(1436743,13090),(1437317,13090),(1437891,14400),(1438466,12764),(1439041,14401),(1439616,13092),(1440191,10146),(1440767,14729),(1441343,14075),(1441919,13421),(1442495,11784),(1442640,3928)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt205) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1442640 : Span ⟨1442640, 23058649285040820, 23064611770358381⟩ ⟨1450832, 23189825309414280, 23195798192128803⟩ :=
  span_trace (rows := [(1443217,13094),(1443794,13095),(1444371,10803),(1444948,14078),(1445525,15060),(1446103,14733),(1446681,12114),(1447259,14734),(1447837,13752),(1448416,12115),(1448995,12116),(1449574,12771),(1450153,14736),(1450733,14082),(1450832,1964)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt206) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1450832 : Span ⟨1450832, 23189825309414280, 23195798192128803⟩ ⟨1459024, 23321280672101280, 23327263952213168⟩ :=
  span_trace (rows := [(1451412,14409),(1451992,11790),(1452572,14410),(1453153,12446),(1453734,13429),(1454315,12774),(1454896,14739),(1455477,18016),(1456059,13758),(1456641,11465),(1457223,13758),(1457805,10810),(1458388,14087),(1458971,13104),(1459024,655)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt207) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1459024 : Span ⟨1459024, 23321280672101280, 23327263952213168⟩ ⟨1467216, 23455968180088620, 23461961857602536⟩ :=
  span_trace (rows := [(1459607,12122),(1460190,15399),(1460774,12450),(1461358,12778),(1461942,16383),(1462526,14745),(1463111,12779),(1463696,14090),(1464281,13763),(1464866,12453),(1465451,15075),(1466037,13764),(1466623,13765),(1467209,14420),(1467216,327)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt207) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1467216 : Span ⟨1467216, 23455968180088620, 23461961857602536⟩ ⟨1475408, 23582301878262600, 23588305260019311⟩ :=
  span_trace (rows := [(1467802,12782),(1468389,8194),(1468976,16061),(1469563,12455),(1470150,13439),(1470738,11800),(1471326,12456),(1471914,16391),(1472502,12457),(1473091,16064),(1473680,12786),(1474269,14098),(1474858,11475),(1475408,11803)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt208) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1475408 : Span ⟨1475408, 23582301878262600, 23588305260019311⟩ ⟨1483600, 23716413380943360, 23722426466954087⟩ :=
  span_trace (rows := [(1475998,10164),(1476588,14099),(1477178,16723),(1477768,13444),(1478359,15084),(1478950,13445),(1479541,15085),(1480132,14429),(1480724,14102),(1481316,13118),(1481908,12791),(1482500,15415),(1483093,13775),(1483600,11808)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt208) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1483600 : Span ⟨1483600, 23716413380943360, 23722426466954087⟩ ⟨1491792, 23848075301490000, 23854098091751209⟩ :=
  span_trace (rows := [(1484193,13776),(1484786,14761),(1485379,11481),(1485973,12137),(1486567,13450),(1487161,15090),(1487755,13122),(1488350,13123),(1488945,13451),(1489540,16076),(1490135,14764),(1490731,15093),(1491327,12140),(1491792,11484)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1491792 : Span ⟨1491792, 23848075301490000, 23854098091751209⟩ ⟨1499984, 23977512219588840, 23983544714097321⟩ :=
  span_trace (rows := [(1492388,15422),(1492984,13454),(1493581,14439),(1494178,14767),(1494775,15096),(1495372,12799),(1495970,12799),(1496568,15753),(1497166,12800),(1497764,13457),(1498363,12144),(1498962,13129),(1499561,13130),(1499984,7549)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt210) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1499984 : Span ⟨1499984, 23977512219588840, 23983544714097321⟩ ⟨1508176, 24113599191732600, 24119641390497947⟩ :=
  span_trace (rows := [(1500583,15100),(1501183,14772),(1501783,14116),(1502383,14773),(1502983,12803),(1503584,14774),(1504185,14446),(1504786,15431),(1505387,16745),(1505989,14119),(1506591,14447),(1507193,15761),(1507795,11493),(1508176,7552)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt210) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1508176 : Span ⟨1508176, 24113599191732600, 24119641390497947⟩ ⟨1516368, 24246323706906180, 24252375609923542⟩ :=
  span_trace (rows := [(1508779,15106),(1509382,14778),(1509985,13464),(1510588,15764),(1511192,13794),(1511796,14122),(1512400,14451),(1513004,11496),(1513609,17408),(1514214,13796),(1514819,14453),(1515424,10840),(1516030,13797),(1516368,8212)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt208) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1516368 : Span ⟨1516368, 24246323706906180, 24252375609923542⟩ ⟨1524560, 24375909651648720, 24381971258913569⟩ :=
  span_trace (rows := [(1516974,13797),(1517580,14126),(1518187,14455),(1518794,13798),(1519401,12485),(1520008,14456),(1520616,13800),(1521224,13143),(1521832,13472),(1522440,12158),(1523048,11830),(1523657,17416),(1524266,14459),(1524560,7558)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt208) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span014 : Span ⟨1426256, 22792600682382960, 22798542372901264⟩ ⟨1524560, 24375909651648720, 24381971258913569⟩ :=
  (span_trans (span_trans (span_trans cert1426256 (span_trans cert1434448 cert1442640)) (span_trans cert1450832 (span_trans cert1459024 cert1467216))) (span_trans (span_trans cert1475408 (span_trans cert1483600 cert1491792)) (span_trans cert1499984 (span_trans cert1508176 cert1516368))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1524560 : Span ⟨1524560, 24375909651648720, 24381971258913569⟩ ⟨1532752, 24501216105701940, 24507287417208102⟩ :=
  span_trace (rows := [(1525169,14788),(1525779,13474),(1526389,14132),(1526999,10517),(1527609,14133),(1528220,14462),(1528831,14134),(1529442,14134),(1530053,13806),(1530665,13149),(1531277,12820),(1531889,12821),(1532501,12163),(1532752,6246)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1532752 : Span ⟨1532752, 24501216105701940, 24507287417208102⟩ ⟨1540944, 24633406204399740, 24639487220157146⟩ :=
  span_trace (rows := [(1533365,12164),(1533978,15781),(1534591,13151),(1535204,13151),(1535818,16440),(1536432,14138),(1537046,15454),(1537660,12824),(1538275,16113),(1538890,13811),(1539505,12496),(1540120,15127),(1540736,14141),(1540944,5919)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1540944 : Span ⟨1540944, 24633406204399740, 24639487220157146⟩ ⟨1549136, 24763139789491620, 24769230509496726⟩ :=
  span_trace (rows := [(1541560,13155),(1542176,14800),(1542792,12169),(1543409,13814),(1544026,12170),(1544643,14144),(1545260,13486),(1545878,15789),(1546496,15461),(1547114,12501),(1547732,15791),(1548351,15133),(1548970,15134),(1549136,3619)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt210) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1549136 : Span ⟨1549136, 24763139789491620, 24769230509496726⟩ ⟨1557328, 24894745565116680, 24900845989372187⟩ :=
  span_trace (rows := [(1549755,14147),(1550374,14806),(1550994,13819),(1551614,11516),(1552234,14478),(1552854,14807),(1553475,17111),(1554096,12175),(1554717,12834),(1555338,16454),(1555960,15797),(1556582,14810),(1557204,14810),(1557328,2303)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt210) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1557328 : Span ⟨1557328, 24894745565116680, 24900845989372187⟩ ⟨1565520, 25025030895363840, 25031141023867843⟩ :=
  span_trace (rows := [(1557950,14481),(1558573,13824),(1559196,16457),(1559819,15470),(1560442,13825),(1561066,13496),(1561690,14484),(1562314,12180),(1562938,9876),(1563563,18106),(1564188,14486),(1564813,13498),(1565438,16133),(1565520,1646)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt211) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1565520 : Span ⟨1565520, 25025030895363840, 25031141023867843⟩ ⟨1573712, 25155365439060780, 25161485271813350⟩ :=
  span_trace (rows := [(1566146,15475),(1566772,13829),(1567398,15805),(1568024,11854),(1568651,14159),(1569278,13172),(1569905,14489),(1570532,14490),(1571160,15149),(1571788,14820),(1572416,16138),(1573044,13832),(1573673,13833),(1573712,988)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt212) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1573712 : Span ⟨1573712, 25155365439060780, 25161485271813350⟩ ⟨1581904, 25285060901057760, 25291189744910794⟩ :=
  span_trace (rows := [(1574341,16139),(1574970,13175),(1575599,15152),(1576229,13505),(1576859,14823),(1577489,14494),(1578119,15483),(1578750,10542),(1579381,15484),(1580012,14825),(1580644,14496),(1581276,15155),(1581904,13838)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt212) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1581904 : Span ⟨1581904, 25285060901057760, 25291189744910794⟩ ⟨1590096, 25414575451640760, 25420713306593997⟩ :=
  span_trace (rows := [(1582536,12850),(1583169,14168),(1583802,14169),(1584435,15817),(1585068,15488),(1585702,15158),(1586336,11204),(1586970,14500),(1587604,11534),(1588239,17138),(1588874,13842),(1589509,16150),(1590096,14832)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt213) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1590096 : Span ⟨1590096, 25414575451640760, 25420713306593997⟩ ⟨1598288, 25543222875101580, 25549369741153769⟩ :=
  span_trace (rows := [(1590732,14173),(1591368,12855),(1592004,12196),(1592640,12856),(1593277,15823),(1593914,14175),(1594551,14505),(1595188,16154),(1595826,16154),(1596464,14506),(1597102,11869),(1597740,15826),(1598288,14507)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt213) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1598288 : Span ⟨1598288, 25543222875101580, 25549369741153769⟩ ⟨1606480, 25676717476792140, 25682873353950274⟩ :=
  span_trace (rows := [(1598927,13519),(1599566,13189),(1600205,12530),(1600845,14839),(1601485,16488),(1602125,17478),(1602765,15500),(1603406,17149),(1604047,15830),(1604688,17810),(1605329,13193),(1605971,14512),(1606480,10555)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt214) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1606480 : Span ⟨1606480, 25676717476792140, 25682873353950274⟩ ⟨1614672, 25805685134250120, 25811850022507668⟩ :=
  span_trace (rows := [(1607122,16822),(1607764,13854),(1608407,13524),(1609050,14514),(1609693,14185),(1610336,14185),(1610980,17155),(1611624,15836),(1612268,13526),(1612912,12537),(1613557,13197),(1614202,12538),(1614672,14188)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt214) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1614672 : Span ⟨1614672, 25805685134250120, 25811850022507668⟩ ⟨1622864, 25936757186546580, 25942931085906578⟩ :=
  span_trace (rows := [(1615317,13528),(1615963,15509),(1616609,13859),(1617255,14519),(1617901,14520),(1618548,17490),(1619195,13861),(1619842,15511),(1620489,14851),(1621137,14852),(1621785,16503),(1622433,12542),(1622864,11552)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt215) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span015 : Span ⟨1524560, 24375909651648720, 24381971258913569⟩ ⟨1622864, 25936757186546580, 25942931085906578⟩ :=
  (span_trans (span_trans (span_trans cert1524560 (span_trans cert1532752 cert1540944)) (span_trans cert1549136 (span_trans cert1557328 cert1565520))) (span_trans (span_trans cert1573712 (span_trans cert1581904 cert1590096)) (span_trans cert1598288 (span_trans cert1606480 cert1614672))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1622864 : Span ⟨1622864, 25936757186546580, 25942931085906578⟩ ⟨1631056, 26069933633681520, 26076116544147004⟩ :=
  span_trace (rows := [(1623513,14853),(1624162,13533),(1624811,15184),(1625460,13534),(1626110,17496),(1626760,15516),(1627410,16176),(1628060,16837),(1628711,15847),(1629362,15848),(1630013,12876),(1630665,16179),(1631056,8254)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt215) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1631056 : Span ⟨1631056, 26069933633681520, 26076116544147004⟩ ⟨1639248, 26200408886256000, 26206600807823073⟩ :=
  span_trace (rows := [(1631708,14198),(1632360,15519),(1633012,16180),(1633665,15520),(1634318,18163),(1634971,16182),(1635624,15191),(1636278,14531),(1636932,17504),(1637586,10899),(1638241,14532),(1638896,10569),(1639248,9248)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt216) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1639248 : Span ⟨1639248, 26200408886256000, 26206600807823073⟩ ⟨1647440, 26330931965985900, 26337132898654631⟩ :=
  span_trace (rows := [(1639903,13543),(1640558,14864),(1641214,13213),(1641870,14535),(1642526,15196),(1643183,15857),(1643840,16518),(1644497,15527),(1645154,13876),(1645812,15528),(1646470,16850),(1647128,16190),(1647440,6608)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt216) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1647440 : Span ⟨1647440, 26330931965985900, 26337132898654631⟩ ⟨1655632, 26463334167720780, 26469544111493880⟩ :=
  span_trace (rows := [(1648098,14539),(1648757,11895),(1649416,14870),(1650075,16523),(1650735,17184),(1651395,14541),(1652055,13880),(1652715,12889),(1653376,19169),(1654037,16195),(1654698,14212),(1655359,18509),(1655632,6610)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt217) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1655632 : Span ⟨1655632, 26463334167720780, 26469544111493880⟩ ⟨1663824, 26591885243723580, 26598104198595493⟩ :=
  span_trace (rows := [(1656294,16196),(1656956,15866),(1657618,13553),(1658281,13884),(1658944,13884),(1659607,14876),(1660270,15207),(1660934,14546),(1661598,13555),(1662262,15209),(1662926,17854),(1663591,15871),(1663824,4959)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt218) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1663824 : Span ⟨1663824, 26591885243723580, 26598104198595493⟩ ⟨1672016, 26724378247739040, 26730606213715453⟩ :=
  span_trace (rows := [(1664489,11573),(1665154,15541),(1665820,14219),(1666486,17857),(1667152,15542),(1667818,18850),(1668485,16866),(1669152,15213),(1669819,18521),(1670486,12568),(1671154,16868),(1671822,14553),(1672016,2976)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt218) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1672016 : Span ⟨1672016, 26724378247739040, 26730606213715453⟩ ⟨1680208, 26858750373759480, 26864987350843104⟩ :=
  span_trace (rows := [(1672684,14554),(1673353,14554),(1674022,17201),(1674691,15216),(1675360,17533),(1676030,16871),(1676700,13564),(1677370,16872),(1678040,13895),(1678711,17866),(1679382,17535),(1680053,14227),(1680208,3970)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt219) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1680208 : Span ⟨1680208, 26858750373759480, 26864987350843104⟩ ⟨1688400, 26988350874592800, 26994596862776751⟩ :=
  span_trace (rows := [(1680880,15882),(1681552,14890),(1682224,14890),(1682896,15883),(1683569,13236),(1684242,11913),(1684915,15554),(1685588,17540),(1686262,17210),(1686936,15224),(1687610,14232),(1688285,17211),(1688400,3309)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt216) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1688400 : Span ⟨1688400, 26988350874592800, 26994596862776751⟩ ⟨1696592, 27117536873412480, 27123791872696160⟩ :=
  span_trace (rows := [(1689075,13571),(1689750,12578),(1690425,16219),(1691101,14896),(1691777,16220),(1692453,16221),(1693129,15559),(1693806,15560),(1694483,16553),(1695160,13905),(1695838,16223),(1696516,16223),(1696592,2648)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt217) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1696592 : Span ⟨1696592, 27117536873412480, 27123791872696160⟩ ⟨1704784, 27249520414250640, 27255784424638085⟩ :=
  span_trace (rows := [(1697270,12913),(1697948,17218),(1698627,16887),(1699306,17219),(1699985,16888),(1700664,15564),(1701344,15564),(1702024,19208),(1702704,13578),(1703385,15897),(1704066,12916),(1704747,15567),(1704784,993)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt217) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1704784 : Span ⟨1704784, 27249520414250640, 27255784424638085⟩ ⟨1712976, 27380630589642000, 27386902917984769⟩ :=
  span_trace (rows := [(1705465,17554),(1706147,13249),(1706829,16893),(1707511,14575),(1708194,16894),(1708877,15569),(1709560,16895),(1710243,15570),(1710927,16564),(1711611,14246),(1712295,16234),(1712976,14909)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt218) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1712976 : Span ⟨1712976, 27380630589642000, 27386902917984769⟩ ⟨1721168, 27509486650404000, 27515767296698841⟩ :=
  span_trace (rows := [(1713661,12590),(1714346,15904),(1715031,16898),(1715717,15242),(1716403,17894),(1717089,15574),(1717775,14249),(1718462,16238),(1719149,14913),(1719836,14582),(1720523,18559),(1721168,13257)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt218) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span016 : Span ⟨1622864, 25936757186546580, 25942931085906578⟩ ⟨1721168, 27509486650404000, 27515767296698841⟩ :=
  (span_trans (span_trans (span_trans cert1622864 (span_trans cert1631056 cert1639248)) (span_trans cert1647440 (span_trans cert1655632 cert1663824))) (span_trans (span_trans cert1672016 (span_trans cert1680208 cert1688400)) (span_trans cert1696592 (span_trans cert1704784 cert1712976))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1721168 : Span ⟨1721168, 27509486650404000, 27515767296698841⟩ ⟨1729360, 27639532844874060, 27645821809122690⟩ :=
  span_trace (rows := [(1721856,16903),(1722544,14915),(1723233,14252),(1723922,13921),(1724611,16242),(1725300,16905),(1725990,13922),(1726680,18564),(1727370,16575),(1728060,16907),(1728751,13592),(1729360,14919)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt219) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1729360 : Span ⟨1729360, 27639532844874060, 27645821809122690⟩ ⟨1737552, 27766864674987240, 27773161957185743⟩ :=
  span_trace (rows := [(1730051,15251),(1730743,14588),(1731435,15583),(1732127,14921),(1732819,16247),(1733512,16579),(1734205,17575),(1734898,13927),(1735591,14923),(1736285,16581),(1736979,15255),(1737552,12271)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt219) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1737552 : Span ⟨1737552, 27766864674987240, 27773161957185743⟩ ⟨1745744, 27897457762582320, 27903763362735401⟩ :=
  span_trace (rows := [(1738247,14924),(1738942,17246),(1739637,17910),(1740332,17911),(1741028,15589),(1741724,15922),(1742420,13268),(1743116,16586),(1743813,16255),(1744510,15260),(1745207,14928),(1745744,12607)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt220) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1745744 : Span ⟨1745744, 27897457762582320, 27903763362735401⟩ ⟨1753936, 28036374161514840, 28042688079634507⟩ :=
  span_trace (rows := [(1746442,17252),(1747140,18911),(1747838,14930),(1748537,16921),(1749236,18581),(1749935,16922),(1750634,18250),(1751334,15596),(1752034,16924),(1752734,16924),(1753435,15597),(1753936,13606)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt220) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1753936 : Span ⟨1753936, 28036374161514840, 28042688079634507⟩ ⟨1762128, 28158079715967960, 28164401952029383⟩ :=
  span_trace (rows := [(1754637,16262),(1755338,13607),(1756040,16594),(1756742,15267),(1757444,15600),(1758146,14936),(1758849,15932),(1759552,15269),(1760255,12946),(1760959,16598),(1761663,11950),(1762128,10623)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt221) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1762128 : Span ⟨1762128, 28158079715967960, 28164401952029383⟩ ⟨1770320, 28289720842099200, 28296051396116713⟩ :=
  span_trace (rows := [(1762832,15271),(1763537,15603),(1764242,18592),(1764947,16600),(1765652,13945),(1766358,17929),(1767064,15273),(1767770,17598),(1768477,16935),(1769184,16935),(1769891,14611),(1770320,10626)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt221) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1770320 : Span ⟨1770320, 28289720842099200, 28296051396116713⟩ ⟨1778512, 28421864499935940, 28428203371910268⟩ :=
  span_trace (rows := [(1771028,15940),(1771736,15608),(1772444,14280),(1773152,16273),(1773861,18931),(1774570,18267),(1775279,15278),(1775989,16940),(1776699,15944),(1777409,14947),(1778119,17273),(1778512,10962)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt222) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1778512 : Span ⟨1778512, 28421864499935940, 28428203371910268⟩ ⟨1786704, 28553822394328440, 28560169584259315⟩ :=
  span_trace (rows := [(1779223,16610),(1779934,16278),(1780645,20265),(1781357,13621),(1782069,16279),(1782781,16944),(1783494,17277),(1784207,15284),(1784920,17278),(1785633,15617),(1786347,15950),(1786704,8972)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt222) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1786704 : Span ⟨1786704, 28553822394328440, 28560169584259315⟩ ⟨1794896, 28684899298655160, 28691254806541311⟩ :=
  span_trace (rows := [(1787418,17944),(1788132,14289),(1788847,16283),(1789562,14955),(1790277,14290),(1790993,18944),(1791709,16950),(1792425,18612),(1793141,15621),(1793858,15954),(1794575,15955),(1794896,9307)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt223) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1794896 : Span ⟨1794896, 28684899298655160, 28691254806541311⟩ ⟨1803088, 28815555462643620, 28821919288484440⟩ :=
  span_trace (rows := [(1795613,17285),(1796331,17618),(1797049,14294),(1797767,13297),(1798486,19946),(1799205,20279),(1799924,15625),(1800643,17621),(1801363,16291),(1802083,15959),(1802803,15627),(1803088,4655)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt223) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1803088 : Span ⟨1803088, 28815555462643620, 28821919288484440⟩ ⟨1811280, 28949480508732960, 28955852652533165⟩ :=
  span_trace (rows := [(1803809,18620),(1804530,14963),(1805251,16294),(1805973,17624),(1806695,18623),(1807417,17293),(1808139,18291),(1808862,14633),(1809585,19955),(1810308,16297),(1811032,16297),(1811280,4323)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt224) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1811280 : Span ⟨1811280, 28949480508732960, 28955852652533165⟩ ⟨1819472, 29076759659660460, 29083140121410462⟩ :=
  span_trace (rows := [(1812004,17628),(1812728,16631),(1813453,14968),(1814178,17630),(1814903,16632),(1815628,17631),(1816354,17964),(1817080,13640),(1817806,15303),(1818533,16967),(1819260,13641),(1819472,4990)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt224) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span017 : Span ⟨1721168, 27509486650404000, 27515767296698841⟩ ⟨1819472, 29076759659660460, 29083140121410462⟩ :=
  (span_trans (span_trans (span_trans cert1721168 (span_trans cert1729360 cert1737552)) (span_trans cert1745744 (span_trans cert1753936 cert1762128))) (span_trans (span_trans cert1770320 (span_trans cert1778512 cert1786704)) (span_trans cert1794896 (span_trans cert1803088 cert1811280))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1819472 : Span ⟨1819472, 29076759659660460, 29083140121410462⟩ ⟨1827664, 29212615120646100, 29219003900358272⟩ :=
  span_trace (rows := [(1820199,16303),(1820927,19964),(1821655,15306),(1822383,15306),(1823111,17636),(1823840,19633),(1824569,16971),(1825298,18636),(1826028,17305),(1826758,18304),(1827488,17639),(1827664,2995)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt225) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1827664 : Span ⟨1827664, 29212615120646100, 29219003900358272⟩ ⟨1835856, 29344820468581860, 29351217566250936⟩ :=
  span_trace (rows := [(1828395,16641),(1829126,17973),(1829857,18639),(1830588,16642),(1831320,17309),(1832052,18308),(1832784,16644),(1833517,15978),(1834250,18309),(1834983,16645),(1835716,14981),(1835856,2663)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt225) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1835856 : Span ⟨1835856, 29344820468581860, 29351217566250936⟩ ⟨1844048, 29472682556287740, 29479087971907454⟩ :=
  span_trace (rows := [(1836590,15647),(1837324,14649),(1838058,16314),(1838793,15649),(1839528,15649),(1840263,16981),(1840999,15317),(1841735,17648),(1842471,16317),(1843207,21646),(1843944,15319),(1844048,3330)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt226) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1844048 : Span ⟨1844048, 29472682556287740, 29479087971907454⟩ ⟨1852240, 29604969695590740, 29611383429167476⟩ :=
  span_trace (rows := [(1844785,16984),(1845522,17318),(1846260,16985),(1846998,17652),(1847736,16986),(1848475,16987),(1849214,17320),(1849953,17654),(1850692,13990),(1851432,16655),(1852172,20987),(1852240,1332)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt226) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1852240 : Span ⟨1852240, 29604969695590740, 29611383429167476⟩ ⟨1860432, 29739144274664880, 29745566326201361⟩ :=
  span_trace (rows := [(1852980,15990),(1853721,17323),(1854462,17990),(1855203,18657),(1855945,18657),(1856687,16325),(1857429,17659),(1858171,17659),(1858914,17327),(1859657,19326),(1860400,15328),(1860432,1332)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1860432 : Span ⟨1860432, 29739144274664880, 29745566326201361⟩ ⟨1868624, 29874053589749820, 29880483266099925⟩ :=
  span_trace (rows := [(1861176,17994),(1861920,16329),(1862664,16329),(1863409,16663),(1864154,18996),(1864899,16997),(1865644,19997),(1866390,18998),(1867136,16999),(1867882,17332),(1868624,17999)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1868624 : Span ⟨1868624, 29874053589749820, 29880483266099925⟩ ⟨1876816, 30003690827383680, 30010128128539803⟩ :=
  span_trace (rows := [(1869371,16667),(1870118,15334),(1870866,18001),(1871614,16668),(1872362,17669),(1873110,16335),(1873859,17003),(1874608,14003),(1875357,19671),(1876107,17338),(1876816,18338)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt228) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1876816 : Span ⟨1876816, 30003690827383680, 30010128128539803⟩ ⟨1885008, 30134057948998080, 30140502874961274⟩ :=
  span_trace (rows := [(1877566,17339),(1878317,17672),(1879068,17006),(1879819,15339),(1880570,16673),(1881322,21009),(1882074,18008),(1882826,15341),(1883579,18009),(1884332,14341),(1885008,17343)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt225) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1885008 : Span ⟨1885008, 30134057948998080, 30140502874961274⟩ ⟨1893200, 30267934474784820, 30274387025560148⟩ :=
  span_trace (rows := [(1885762,19011),(1886516,16677),(1887270,18679),(1888024,14677),(1888779,17346),(1889534,21016),(1890289,16679),(1891045,17347),(1891801,17681),(1892557,17682),(1893200,16348)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt226) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1893200 : Span ⟨1893200, 30267934474784820, 30274387025560148⟩ ⟨1901392, 30395836765027140, 30402296940605983⟩ :=
  span_trace (rows := [(1893957,17683),(1894714,16348),(1895471,15682),(1896229,20353),(1896987,16016),(1897745,18019),(1898504,16684),(1899263,18020),(1900022,15017),(1900782,19356),(1901392,11346)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt226) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1901392 : Span ⟨1901392, 30395836765027140, 30402296940605983⟩ ⟨1909584, 30527478584305560, 30533946384693313⟩ :=
  span_trace (rows := [(1902152,16353),(1902912,17688),(1903673,17021),(1904434,16020),(1905195,19025),(1905957,16021),(1906719,18025),(1907481,16690),(1908243,20696),(1909006,17358),(1909584,15022)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1909584 : Span ⟨1909584, 30527478584305560, 30533946384693313⟩ ⟨1917776, 30663094216366920, 30669569641569316⟩ :=
  span_trace (rows := [(1910347,17693),(1911111,19029),(1911875,15691),(1912639,19364),(1913404,17027),(1914169,19365),(1914934,16694),(1915699,18364),(1916465,19367),(1917231,17698),(1917776,15360)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span018 : Span ⟨1819472, 29076759659660460, 29083140121410462⟩ ⟨1917776, 30663094216366920, 30669569641569316⟩ :=
  (span_trans (span_trans (span_trans cert1819472 (span_trans cert1827664 cert1835856)) (span_trans cert1844048 (span_trans cert1852240 cert1860432))) (span_trans (span_trans cert1868624 (span_trans cert1876816 cert1885008)) (span_trans cert1893200 (span_trans cert1901392 cert1909584))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1917776 : Span ⟨1917776, 30663094216366920, 30669569641569316⟩ ⟨1925968, 30789953320103340, 30796436370107746⟩ :=
  span_trace (rows := [(1918543,17364),(1919310,14025),(1920077,16030),(1920845,19036),(1921613,17032),(1922381,15697),(1923149,19037),(1923918,18704),(1924687,16700),(1925456,16701),(1925968,12693)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt228) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1925968 : Span ⟨1925968, 30789953320103340, 30796436370107746⟩ ⟨1934160, 30923795881678260, 30930286556494751⟩ :=
  span_trace (rows := [(1926738,20376),(1927508,19708),(1928279,18707),(1929050,18039),(1929821,18374),(1930592,19376),(1931364,16370),(1932136,19378),(1932908,16037),(1933681,15369),(1934160,11360)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt228) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1934160 : Span ⟨1934160, 30923795881678260, 30930286556494751⟩ ⟨1942352, 31056056681388420, 31062554981014714⟩ :=
  span_trace (rows := [(1934933,18043),(1935706,16373),(1936480,18378),(1937254,17376),(1938028,17042),(1938803,17043),(1939578,21054),(1940353,17712),(1941129,18381),(1941905,18047),(1942352,11363)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt229) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1942352 : Span ⟨1942352, 31056056681388420, 31062554981014714⟩ ⟨1950544, 31187891195582880, 31194397120018362⟩ :=
  span_trace (rows := [(1943128,17045),(1943905,19720),(1944682,16378),(1945459,19052),(1946237,19721),(1947015,19722),(1947793,18051),(1948572,17717),(1949351,15712),(1950130,16381),(1950544,10698)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt229) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1950544 : Span ⟨1950544, 31187891195582880, 31194397120018362⟩ ⟨1958736, 31316751415227960, 31323264964468339⟩ :=
  span_trace (rows := [(1951324,16716),(1952104,17051),(1952884,17051),(1953665,19727),(1954446,20730),(1955227,18056),(1956009,17722),(1956791,17054),(1957573,16385),(1958356,16051),(1958736,9363)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt230) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1958736 : Span ⟨1958736, 31316751415227960, 31323264964468339⟩ ⟨1966928, 31447041597505380, 31453562771552719⟩ :=
  span_trace (rows := [(1959519,17055),(1960302,19731),(1961086,18060),(1961870,18395),(1962654,19064),(1963439,19065),(1964224,16724),(1965009,17059),(1965795,17394),(1966581,16056),(1966928,9366)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt230) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1966928 : Span ⟨1966928, 31447041597505380, 31453562771552719⟩ ⟨1975120, 31569948376021440, 31576477174865087⟩ :=
  span_trace (rows := [(1967714,16726),(1968501,18064),(1969288,17061),(1970075,15389),(1970863,18066),(1971651,17063),(1972439,16729),(1973227,17733),(1974016,19072),(1974805,14722),(1975120,6692)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt231) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1975120 : Span ⟨1975120, 31569948376021440, 31576477174865087⟩ ⟨1983312, 31703793017037900, 31710329440693635⟩ :=
  span_trace (rows := [(1975910,16731),(1976700,18404),(1977490,18405),(1978280,19409),(1979071,18071),(1979862,19410),(1980653,19076),(1981445,17738),(1982237,20416),(1983029,21086),(1983312,4351)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt231) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1983312 : Span ⟨1983312, 31703793017037900, 31710329440693635⟩ ⟨1991504, 31833961898558820, 31840505947021340⟩ :=
  span_trace (rows := [(1984105,19078),(1984898,19079),(1985691,16736),(1986485,16737),(1987279,19415),(1988073,18077),(1988868,20086),(1989663,15065),(1990458,19417),(1991254,18413),(1991504,5691)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt232) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1991504 : Span ⟨1991504, 31833961898558820, 31840505947021340⟩ ⟨1999696, 31970203442523720, 31976755115801786⟩ :=
  span_trace (rows := [(1992300,19419),(1993096,18080),(1993893,19085),(1994690,18751),(1995487,17077),(1996285,19086),(1997083,21096),(1997881,20427),(1998680,20762),(1999479,16744),(1999696,6028)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt232) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert1999696 : Span ⟨1999696, 31970203442523720, 31976755115801786⟩ ⟨2007888, 32102534943246240, 32109094241334211⟩ :=
  span_trace (rows := [(2000495,18084),(2001295,16075),(2002095,18755),(2002895,18756),(2003696,19091),(2004497,16747),(2005298,21102),(2006100,18423),(2006902,18088),(2007704,21104),(2007888,4689)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt232) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2007888 : Span ⟨2007888, 32102534943246240, 32109094241334211⟩ ⟨2016080, 32236298486042640, 32242865408942582⟩ :=
  span_trace (rows := [(2008691,20770),(2009494,17420),(2010297,19096),(2011101,17086),(2011905,17421),(2012709,18092),(2013514,20103),(2014319,21444),(2015124,19434),(2015930,19099),(2016080,3015)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt233) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span019 : Span ⟨1917776, 30663094216366920, 30669569641569316⟩ ⟨2016080, 32236298486042640, 32242865408942582⟩ :=
  (span_trans (span_trans (span_trans cert1917776 (span_trans cert1925968 cert1934160)) (span_trans cert1942352 (span_trans cert1950544 cert1958736))) (span_trans (span_trans cert1966928 (span_trans cert1975120 cert1983312)) (span_trans cert1991504 (span_trans cert1999696 cert2007888))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2016080 : Span ⟨2016080, 32236298486042640, 32242865408942582⟩ ⟨2024272, 32368008926891880, 32374583474600831⟩ :=
  span_trace (rows := [(2016886,19770),(2017692,16420),(2018499,17425),(2019306,20442),(2020113,17761),(2020921,19438),(2021729,20109),(2022537,18098),(2023346,19439),(2024155,17429),(2024272,3687)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt233) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2024272 : Span ⟨2024272, 32368008926891880, 32374583474600831⟩ ⟨2032464, 32496966880289340, 32503549052803329⟩ :=
  span_trace (rows := [(2025081,14413),(2025891,19776),(2026701,17430),(2027511,19777),(2028322,20448),(2029133,19108),(2029944,19108),(2030755,19109),(2031567,15757),(2032379,19445),(2032464,1676)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt234) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2032464 : Span ⟨2032464, 32496966880289340, 32503549052803329⟩ ⟨2040656, 32631306428392320, 32637896225719111⟩ :=
  span_trace (rows := [(2033276,23134),(2034089,19782),(2034902,18776),(2035715,18441),(2036529,17771),(2037343,19784),(2038157,16431),(2038972,18444),(2039787,17438),(2040602,22804),(2040656,1006)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt234) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2040656 : Span ⟨2040656, 32631306428392320, 32637896225719111⟩ ⟨2048848, 32757545858549820, 32764143280677727⟩ :=
  span_trace (rows := [(2041472,14421),(2042288,20123),(2043104,20458),(2043921,19453),(2044738,16770),(2045555,16435),(2046373,20796),(2047191,20126),(2048009,16101),(2048828,16772),(2048848,670)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt235) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2048848 : Span ⟨2048848, 32757545858549820, 32764143280677727⟩ ⟨2057040, 32887774350728220, 32894378704515817⟩ :=
  span_trace (rows := [(2049667,19457),(2050486,18451),(2051306,19122),(2052126,18116),(2052946,17781),(2053767,17782),(2054588,19124),(2055409,21473),(2056231,15099),(2057040,21475)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt235) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2057040 : Span ⟨2057040, 32887774350728220, 32894378704515817⟩ ⟨2065232, 33022459086126840, 33029070371580556⟩ :=
  span_trace (rows := [(2057862,19462),(2058685,19462),(2059508,19799),(2060331,20135),(2061155,16779),(2061979,18458),(2062803,19465),(2063628,20473),(2064453,22487),(2065232,17789)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt236) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2065232 : Span ⟨2065232, 33022459086126840, 33029070371580556⟩ ⟨2073424, 33153689175980340, 33160307393095191⟩ :=
  span_trace (rows := [(2066058,16782),(2066884,19803),(2067710,18461),(2068537,19469),(2069364,18127),(2070191,20813),(2071019,19806),(2071847,18464),(2072675,18464),(2073424,19136)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt236) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2073424 : Span ⟨2073424, 33153689175980340, 33160307393095191⟩ ⟨2081616, 33280301519320680, 33286926668090004⟩ :=
  span_trace (rows := [(2074253,15444),(2075082,18802),(2075912,19138),(2076742,17460),(2077572,16117),(2078403,20147),(2079234,21491),(2080065,19812),(2080897,18805),(2081616,15447)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt237) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2081616 : Span ⟨2081616, 33280301519320680, 33286926668090004⟩ ⟨2089808, 33412534593143640, 33419166673575546⟩ :=
  span_trace (rows := [(2082448,15784),(2083280,22165),(2084113,18807),(2084946,16121),(2085779,20823),(2086613,20152),(2087447,20825),(2088281,18810),(2089116,21833),(2089808,15452)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt237) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2089808 : Span ⟨2089808, 33412534593143640, 33419166673575546⟩ ⟨2098000, 33540843760780620, 33547482772869447⟩ :=
  span_trace (rows := [(2090643,19147),(2091479,17468),(2092315,19820),(2093151,20157),(2093988,19149),(2094825,18478),(2095662,17806),(2096500,17807),(2097338,18479),(2098000,16800)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt234) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2098000 : Span ⟨2098000, 33540843760780620, 33547482772869447⟩ ⟨2106192, 33672913251869100, 33679559195620273⟩ :=
  span_trace (rows := [(2098839,18480),(2099678,19489),(2100517,18817),(2101357,22514),(2102197,17810),(2103037,21171),(2103878,18147),(2104719,20836),(2105560,19829),(2106192,13443)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt235) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2106192 : Span ⟨2106192, 33672913251869100, 33679559195620273⟩ ⟨2114384, 33804552991705980, 33811205867118879⟩ :=
  span_trace (rows := [(2107034,22855),(2107876,17141),(2108719,21175),(2109562,17814),(2110405,20840),(2111249,18488),(2112093,19833),(2112937,17144),(2113782,19498),(2114384,15128)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt235) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span020 : Span ⟨2016080, 32236298486042640, 32242865408942582⟩ ⟨2114384, 33804552991705980, 33811205867118879⟩ :=
  (span_trans (span_trans (span_trans cert2016080 (span_trans cert2024272 cert2032464)) (span_trans cert2040656 (span_trans cert2048848 cert2057040))) (span_trans (span_trans cert2065232 (span_trans cert2073424 cert2081616)) (span_trans cert2089808 (span_trans cert2098000 cert2106192))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2114384 : Span ⟨2114384, 33804552991705980, 33811205867118879⟩ ⟨2122576, 33935062208492280, 33941722015565274⟩ :=
  span_trace (rows := [(2115229,20171),(2116075,19163),(2116921,20845),(2117767,21181),(2118614,19501),(2119461,15130),(2120308,21519),(2121156,17821),(2122004,19167),(2122576,13787)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt236) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2122576 : Span ⟨2122576, 33935062208492280, 33941722015565274⟩ ⟨2130768, 34067704932298620, 34074371671034787⟩ :=
  span_trace (rows := [(2123425,19504),(2124274,18832),(2125123,17823),(2125973,20178),(2126823,21188),(2127673,19507),(2128524,20852),(2129375,20517),(2130226,20181),(2130768,12781)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt236) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2130768 : Span ⟨2130768, 34067704932298620, 34074371671034787⟩ ⟨2138960, 34197583385151120, 34204257055546472⟩ :=
  span_trace (rows := [(2131620,18836),(2132472,20182),(2133324,19174),(2134177,18165),(2135030,17829),(2135884,19848),(2136738,22540),(2137592,20186),(2138447,19513),(2138960,11102)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt237) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2138960 : Span ⟨2138960, 34197583385151120, 34204257055546472⟩ ⟨2147152, 34331461297232220, 34338141899292527⟩ :=
  span_trace (rows := [(2139815,17832),(2140670,21870),(2141526,18169),(2142382,22544),(2143238,19180),(2144095,19853),(2144952,23556),(2145809,20527),(2146667,18172),(2147152,11442)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt237) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2147152 : Span ⟨2147152, 34331461297232220, 34338141899292527⟩ ⟨2155344, 34461875552854860, 34468563086575125⟩ :=
  span_trace (rows := [(2148010,18510),(2148869,20530),(2149728,19184),(2150587,16155),(2151447,21204),(2152307,19859),(2153167,21542),(2154028,19523),(2154889,18850),(2155344,12791)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt238) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2155344 : Span ⟨2155344, 34461875552854860, 34468563086575125⟩ ⟨2163536, 34597457913851580, 34604152379239259⟩ :=
  span_trace (rows := [(2156206,18851),(2157068,20535),(2157930,24912),(2158793,21883),(2159656,19863),(2160519,20200),(2161383,18518),(2162247,20202),(2163111,20202),(2163536,10438)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt238) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2163536 : Span ⟨2163536, 34597457913851580, 34604152379239259⟩ ⟨2171728, 34723738932839880, 34730440329881554⟩ :=
  span_trace (rows := [(2164401,18183),(2165266,19530),(2166132,19531),(2166998,16500),(2167864,18521),(2168731,23573),(2169598,18186),(2170465,20544),(2171333,19197),(2171728,8420)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt239) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2171728 : Span ⟨2171728, 34723738932839880, 34730440329881554⟩ ⟨2179920, 34856589600800220, 34863297929505367⟩ :=
  span_trace (rows := [(2172596,21892),(2173465,22230),(2174334,19199),(2175203,18189),(2176073,19200),(2176943,23916),(2177813,21222),(2178684,20212),(2179555,16844),(2179920,8759)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt239) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2179920 : Span ⟨2179920, 34856589600800220, 34863297929505367⟩ ⟨2188112, 34985270295325680, 34991985555688284⟩ :=
  span_trace (rows := [(2180791,20213),(2181663,20888),(2182535,17182),(2183408,17857),(2184281,21563),(2185154,20553),(2186028,20554),(2186902,20554),(2187776,17522),(2188112,8761)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt239) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2188112 : Span ⟨2188112, 34985270295325680, 34991985555688284⟩ ⟨2196304, 35117488119910680, 35124210311935844⟩ :=
  span_trace (rows := [(2188987,21230),(2189862,21567),(2190737,21568),(2191613,19546),(2192489,18199),(2193365,21569),(2194242,20896),(2195119,20222),(2195997,18875),(2196304,7078)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt240) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2196304 : Span ⟨2196304, 35117488119910680, 35124210311935844⟩ ⟨2204496, 35244833119820280, 35251562243500974⟩ :=
  span_trace (rows := [(2197182,19887),(2198060,20224),(2198939,18202),(2199818,15506),(2200697,19552),(2201577,22249),(2202457,19890),(2203337,20228),(2204218,22251),(2204496,5731)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt240) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2204496 : Span ⟨2204496, 35244833119820280, 35251562243500974⟩ ⟨2212688, 35379923346319200, 35386659401666598⟩ :=
  span_trace (rows := [(2205377,20229),(2206259,18544),(2207141,22927),(2208023,21916),(2208906,20231),(2209789,20906),(2210672,26302),(2211556,16861),(2212440,20908),(2212688,6070)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt241) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span021 : Span ⟨2114384, 33804552991705980, 33811205867118879⟩ ⟨2212688, 35379923346319200, 35386659401666598⟩ :=
  (span_trans (span_trans (span_trans cert2114384 (span_trans cert2122576 cert2130768)) (span_trans cert2138960 (span_trans cert2147152 cert2155344))) (span_trans (span_trans cert2163536 (span_trans cert2171728 cert2179920)) (span_trans cert2188112 (span_trans cert2196304 cert2204496))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2212688 : Span ⟨2212688, 35379923346319200, 35386659401666598⟩ ⟨2220880, 35501956759388460, 35508699746383725⟩ :=
  span_trace (rows := [(2213573,18548),(2214458,15176),(2215343,20910),(2216229,20573),(2217115,21585),(2218001,18213),(2218888,18214),(2219775,19901),(2220662,20576),(2220880,2361)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt241) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2220880 : Span ⟨2220880, 35501956759388460, 35508699746383725⟩ ⟨2229072, 35637114914311020, 35643864832973087⟩ :=
  span_trace (rows := [(2221768,20239),(2222656,22601),(2223545,20578),(2224434,18217),(2225323,22603),(2226213,19567),(2227103,22604),(2227993,22942),(2228884,21593),(2229072,4048)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt242) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2229072 : Span ⟨2229072, 35637114914311020, 35643864832973087⟩ ⟨2237264, 35768796936125880, 35775553786449734⟩ :=
  span_trace (rows := [(2229963,20919),(2230854,20582),(2231746,20245),(2232638,18221),(2233531,22271),(2234424,20922),(2235317,21597),(2236211,23960),(2237105,17886),(2237264,3374)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt242) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2237264 : Span ⟨2237264, 35768796936125880, 35775553786449734⟩ ⟨2245456, 35897939959820400, 35904703741802378⟩ :=
  span_trace (rows := [(2238158,19574),(2239053,21937),(2239948,18225),(2240843,22614),(2241739,20589),(2242635,16202),(2243532,22953),(2244429,18228),(2245326,23292),(2245456,2700)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt243) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2245456 : Span ⟨2245456, 35897939959820400, 35904703741802378⟩ ⟨2253648, 36026647687085880, 36033418400725354⟩ :=
  span_trace (rows := [(2246354,21605),(2247252,19242),(2248150,22281),(2249049,21606),(2249948,18569),(2250847,17894),(2251747,20595),(2252647,19921),(2253548,22285),(2253648,1688)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt243) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2253648 : Span ⟨2253648, 36026647687085880, 36033418400725354⟩ ⟨2261840, 36164046786841380, 36170824432150889⟩ :=
  span_trace (rows := [(2254549,21272),(2255450,21948),(2256352,22624),(2257254,22287),(2258156,21612),(2259059,23302),(2259962,18912),(2260865,24654),(2261769,18913),(2261840,2701)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt243) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2261840 : Span ⟨2261840, 36164046786841380, 36170824432150889⟩ ⟨2270032, 36296797641607800, 36303582218580638⟩ :=
  span_trace (rows := [(2262744,17562),(2263649,21616),(2264554,22292),(2265459,19928),(2266365,22631),(2267271,22970),(2268177,19592),(2269084,22633),(2269991,21620),(2270032,675)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt244) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2270032 : Span ⟨2270032, 36296797641607800, 36303582218580638⟩ ⟨2278224, 36432391786106580, 36439183294746849⟩ :=
  span_trace (rows := [(2270940,22634),(2271848,23311),(2272756,22973),(2273665,21623),(2274574,21961),(2275483,21962),(2276393,19597),(2277303,17570),(2278213,23653),(2278224,337)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt244) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2278224 : Span ⟨2278224, 36432391786106580, 36439183294746849⟩ ⟨2286416, 36555604935676200, 36562402682818857⟩ :=
  span_trace (rows := [(2279135,20274),(2280046,18923),(2280958,19600),(2281870,21628),(2282782,18925),(2283695,16898),(2284608,20616),(2285521,21630),(2286416,19265)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt245) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2286416 : Span ⟨2286416, 36555604935676200, 36562402682818857⟩ ⟨2294608, 36687282798607980, 36694086784265237⟩ :=
  span_trace (rows := [(2287330,23321),(2288244,19942),(2289159,21295),(2290074,22647),(2290990,20620),(2291906,19944),(2292822,22987),(2293739,19945),(2294608,19270)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt245) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2294608 : Span ⟨2294608, 36687282798607980, 36694086784265237⟩ ⟨2302800, 36821571746966820, 36828381971142444⟩ :=
  span_trace (rows := [(2295525,20961),(2296443,19947),(2297361,20962),(2298279,23667),(2299198,21301),(2300117,21978),(2301037,23331),(2301957,22655),(2302800,18936)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt246) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2302800 : Span ⟨2302800, 36821571746966820, 36828381971142444⟩ ⟨2310992, 36952611221345820, 36959427684035123⟩ :=
  span_trace (rows := [(2303721,19951),(2304642,21981),(2305563,17923),(2306485,20629),(2307407,20968),(2308329,22998),(2309252,22660),(2310175,21308),(2310992,20632)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt246) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span022 : Span ⟨2212688, 35379923346319200, 35386659401666598⟩ ⟨2310992, 36952611221345820, 36959427684035123⟩ :=
  (span_trans (span_trans (span_trans cert2212688 (span_trans cert2220880 cert2229072)) (span_trans cert2237264 (span_trans cert2245456 cert2253648))) (span_trans (span_trans cert2261840 (span_trans cert2270032 cert2278224)) (span_trans cert2286416 (span_trans cert2294608 cert2302800))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2310992 : Span ⟨2310992, 36952611221345820, 36959427684035123⟩ ⟨2319184, 37077819941646660, 37084642642841230⟩ :=
  span_trace (rows := [(2311916,21985),(2312840,16236),(2313765,20295),(2314690,19619),(2315615,23003),(2316541,21989),(2317467,17253),(2318393,21313),(2319184,18945)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt247) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2319184 : Span ⟨2319184, 37077819941646660, 37084642642841230⟩ ⟨2327376, 37206341905467900, 37213170845172517⟩ :=
  span_trace (rows := [(2320111,21652),(2321039,19961),(2321967,18609),(2322895,22669),(2323824,23008),(2324753,19625),(2325682,18272),(2326612,21995),(2327376,19627)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt244) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2327376 : Span ⟨2327376, 37206341905467900, 37213170845172517⟩ ⟨2335568, 37337241364116540, 37344076542334634⟩ :=
  span_trace (rows := [(2328306,23688),(2329237,20305),(2330168,20982),(2331100,19290),(2332032,19291),(2332964,21999),(2333897,25046),(2334830,21323),(2335568,16924)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt244) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2335568 : Span ⟨2335568, 37337241364116540, 37344076542334634⟩ ⟨2343760, 37467702060600240, 37474543477331178⟩ :=
  span_trace (rows := [(2336502,23694),(2337436,20309),(2338370,19971),(2339305,20311),(2340240,20311),(2341176,23358),(2342112,23359),(2343048,21667),(2343760,15235)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt245) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2343760 : Span ⟨2343760, 37467702060600240, 37474543477331178⟩ ⟨2351952, 37594674147327000, 37601521802565749⟩ :=
  span_trace (rows := [(2344697,21668),(2345634,20314),(2346572,17606),(2347510,22686),(2348449,22009),(2349388,22687),(2350327,19978),(2351267,22011),(2351952,14223)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt245) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2351952 : Span ⟨2351952, 37594674147327000, 37601521802565749⟩ ⟨2360144, 37727311325955900, 37734165219710633⟩ :=
  span_trace (rows := [(2352892,22012),(2353833,20658),(2354774,22352),(2355715,22014),(2356657,19982),(2357599,21676),(2358542,23370),(2359485,25065),(2360144,14226)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt246) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2360144 : Span ⟨2360144, 37727311325955900, 37734165219710633⟩ ⟨2368336, 37859744719313880, 37866604851584303⟩ :=
  span_trace (rows := [(2361088,19985),(2362032,21679),(2362976,22696),(2363921,22358),(2364866,25068),(2365811,22020),(2366757,22021),(2367703,20666),(2368336,14568)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt246) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2368336 : Span ⟨2368336, 37859744719313880, 37866604851584303⟩ ⟨2376528, 37988215390243800, 37995081761024196⟩ :=
  span_trace (rows := [(2369283,23039),(2370230,21006),(2371178,22362),(2372126,19652),(2373074,24058),(2374023,20670),(2374972,17959),(2375921,21349),(2376528,15249)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt246) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2376528 : Span ⟨2376528, 37988215390243800, 37995081761024196⟩ ⟨2384720, 38120241213059940, 38127113822355438⟩ :=
  span_trace (rows := [(2377478,23044),(2378428,19317),(2379379,22029),(2380330,20674),(2381282,25758),(2382234,23047),(2383186,23387),(2384139,20676),(2384720,12541)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt247) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2384720 : Span ⟨2384720, 38120241213059940, 38127113822355438⟩ ⟨2392912, 38254177349504160, 38261056197317516⟩ :=
  span_trace (rows := [(2385673,18982),(2386627,25423),(2387581,25424),(2388536,20339),(2389491,21696),(2390446,26104),(2391402,21358),(2392358,22376),(2392912,11527)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt247) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2392912 : Span ⟨2392912, 38254177349504160, 38261056197317516⟩ ⟨2401104, 38384618637866820, 38391503724192992⟩ :=
  span_trace (rows := [(2393869,18986),(2394826,22716),(2395783,18987),(2396741,22379),(2397699,25092),(2398658,27127),(2399617,20007),(2400576,22381),(2401104,10512)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt248) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2401104 : Span ⟨2401104, 38384618637866820, 38391503724192992⟩ ⟨2409296, 38512739962618020, 38519631287453661⟩ :=
  span_trace (rows := [(2402064,19330),(2403024,23061),(2403985,24418),(2404946,21366),(2405907,22724),(2406869,20350),(2407831,24082),(2408794,18316),(2409296,11193)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt248) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span023 : Span ⟨2310992, 36952611221345820, 36959427684035123⟩ ⟨2409296, 38512739962618020, 38519631287453661⟩ :=
  (span_trans (span_trans (span_trans cert2310992 (span_trans cert2319184 cert2327376)) (span_trans cert2335568 (span_trans cert2343760 cert2351952))) (span_trans (span_trans cert2360144 (span_trans cert2368336 cert2376528)) (span_trans cert2384720 (span_trans cert2392912 cert2401104))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2409296 : Span ⟨2409296, 38512739962618020, 38519631287453661⟩ ⟨2417488, 38644652802443820, 38651550365794400⟩ :=
  span_trace (rows := [(2410259,19673),(2411223,25441),(2412187,18318),(2413151,22389),(2414116,26121),(2415081,23069),(2416047,20016),(2417013,23409),(2417488,11874)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt248) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2417488 : Span ⟨2417488, 38644652802443820, 38651550365794400⟩ ⟨2425680, 38775184893087060, 38782088694950587⟩ :=
  span_trace (rows := [(2418454,24089),(2419421,21036),(2420388,23072),(2421356,22055),(2422324,23752),(2423292,23413),(2424261,20360),(2425230,19682),(2425680,10859)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt249) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2425680 : Span ⟨2425680, 38775184893087060, 38782088694950587⟩ ⟨2433872, 38903864894465340, 38910774934839142⟩ :=
  span_trace (rows := [(2426650,24094),(2427620,22738),(2428591,22399),(2429562,21721),(2430533,19685),(2431505,23758),(2432477,21043),(2433449,21044),(2433872,9164)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt249) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2433872 : Span ⟨2433872, 38903864894465340, 38910774934839142⟩ ⟨2442064, 39034692265807260, 39041608544694435⟩ :=
  span_trace (rows := [(2434845,24439),(2435818,23761),(2436792,21386),(2437766,21386),(2438741,20029),(2439716,20029),(2440691,26141),(2441667,23765),(2442064,7808)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt250) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2442064 : Span ⟨2442064, 39034692265807260, 39041608544694435⟩ ⟨2450256, 39167432030218800, 39174354547622107⟩ :=
  span_trace (rows := [(2443040,21729),(2444017,22408),(2444994,24446),(2445971,24107),(2446949,21392),(2447927,20713),(2448906,24788),(2449885,22752),(2450256,9168)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt250) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2450256 : Span ⟨2450256, 39167432030218800, 39174354547622107⟩ ⟨2458448, 39299026022341800, 39305954778259586⟩ :=
  span_trace (rows := [(2451236,19017),(2452216,24791),(2453196,26150),(2454177,24113),(2455158,20378),(2456140,23095),(2457122,21058),(2458104,21738),(2458448,9510)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt251) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2458448 : Span ⟨2458448, 39299026022341800, 39305954778259586⟩ ⟨2466640, 39432297430640400, 39439232425075085⟩ :=
  span_trace (rows := [(2459431,24116),(2460414,22079),(2461398,25816),(2462382,20382),(2463366,21401),(2464351,24120),(2465336,26159),(2466322,19704),(2466640,8493)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt251) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2466640 : Span ⟨2466640, 39432297430640400, 39439232425075085⟩ ⟨2474832, 39559710358973640, 39566651591916772⟩ :=
  span_trace (rows := [(2467626,22083),(2468613,21404),(2469600,21065),(2470587,22085),(2471575,24804),(2472563,22086),(2473552,24126),(2474541,17330),(2474832,8835)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt251) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2474832 : Span ⟨2474832, 39559710358973640, 39566651591916772⟩ ⟨2483024, 39689744076794460, 39696691548249820⟩ :=
  span_trace (rows := [(2475821,21409),(2476811,24128),(2477801,21750),(2478792,23789),(2479783,22091),(2480774,22771),(2481766,21752),(2482758,22092),(2483024,7817)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt252) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2483024 : Span ⟨2483024, 39689744076794460, 39696691548249820⟩ ⟨2491216, 39822397890955680, 39829351600927048⟩ :=
  span_trace (rows := [(2484017,20054),(2485010,23793),(2486004,23114),(2486998,26174),(2487992,25155),(2488987,23116),(2489982,21757),(2490977,22777),(2491216,5439)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt252) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2491216 : Span ⟨2491216, 39822397890955680, 39829351600927048⟩ ⟨2499408, 39951310789786440, 39958270738268419⟩ :=
  span_trace (rows := [(2492212,21418),(2493208,20059),(2494205,23119),(2495202,24480),(2496200,21761),(2497198,23801),(2498196,24822),(2499195,22782),(2499408,3740)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt253) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2499408 : Span ⟨2499408, 39951310789786440, 39958270738268419⟩ ⟨2507600, 40083081534440340, 40090047721437053⟩ :=
  span_trace (rows := [(2500407,23463),(2501407,22784),(2502407,26185),(2503407,21425),(2504408,22446),(2505409,27208),(2506411,20746),(2507413,23468),(2507600,2380)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt253) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span024 : Span ⟨2409296, 38512739962618020, 38519631287453661⟩ ⟨2507600, 40083081534440340, 40090047721437053⟩ :=
  (span_trans (span_trans (span_trans cert2409296 (span_trans cert2417488 cert2425680)) (span_trans cert2433872 (span_trans cert2442064 cert2450256))) (span_trans (span_trans cert2458448 (span_trans cert2466640 cert2474832)) (span_trans cert2483024 (span_trans cert2491216 cert2499408))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2507600 : Span ⟨2507600, 40083081534440340, 40090047721437053⟩ ⟨2515792, 40218183544441320, 40225155969957573⟩ :=
  span_trace (rows := [(2508603,24489),(2509606,22449),(2510609,22790),(2511613,24151),(2512617,23471),(2513622,24152),(2514627,24153),(2515632,25174),(2515792,4082)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt253) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2515792 : Span ⟨2515792, 40218183544441320, 40225155969957573⟩ ⟨2523984, 40345769066422380, 40352747730447329⟩ :=
  span_trace (rows := [(2516798,17350),(2517804,21433),(2518811,21774),(2519818,24837),(2520825,22456),(2521833,22796),(2522841,23818),(2523850,24499),(2523984,5104)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt254) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2523984 : Span ⟨2523984, 40345769066422380, 40352747730447329⟩ ⟨2532176, 40481637697204440, 40488622599750035⟩ :=
  span_trace (rows := [(2524993,27562),(2526002,22799),(2527012,24501),(2528022,20418),(2529033,22120),(2530044,27226),(2531056,25525),(2532068,22803),(2532176,3063)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt254) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2532176 : Span ⟨2532176, 40481637697204440, 40488622599750035⟩ ⟨2540368, 40608098241312360, 40615089382365028⟩ :=
  span_trace (rows := [(2533188,22463),(2534201,21442),(2535214,25187),(2536228,21103),(2537242,22806),(2538256,20424),(2539271,26552),(2540286,21446),(2540368,1021)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt255) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2540368 : Span ⟨2540368, 40608098241312360, 40615089382365028⟩ ⟨2548560, 40736709621119820, 40743707000682664⟩ :=
  span_trace (rows := [(2541384,22468),(2542400,23490),(2543416,23490),(2544433,24512),(2545450,22811),(2546468,24514),(2547486,19407),(2548504,23153),(2548560,1702)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt255) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2548560 : Span ⟨2548560, 40736709621119820, 40743707000682664⟩ ⟨2556752, 40869126378945480, 40876129997023990⟩ :=
  span_trace (rows := [(2549579,26218),(2550598,20771),(2551618,22815),(2552638,24858),(2553659,25881),(2554680,23498),(2555701,24860),(2556723,21796),(2556752,340)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt256) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2556752 : Span ⟨2556752, 40869126378945480, 40876129997023990⟩ ⟨2564944, 41000864545681920, 41007874402275117⟩ :=
  span_trace (rows := [(2557774,21456),(2558797,24181),(2559820,24182),(2560843,24183),(2561867,25546),(2562891,22821),(2563916,24866),(2564941,22823),(2564944,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt256) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2564944 : Span ⟨2564944, 41000864545681920, 41007874402275117⟩ ⟨2573136, 41132395461411540, 41139410863371944⟩ :=
  span_trace (rows := [(2565969,19076),(2566995,25549),(2568021,25550),(2569048,25210),(2570075,20441),(2571103,26915),(2572131,23168),(2573136,23850)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt253) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2573136 : Span ⟨2573136, 41132395461411540, 41139410863371944⟩ ⟨2581328, 41268442231018860, 41275463178352986⟩ :=
  span_trace (rows := [(2574165,21125),(2575194,26577),(2576224,24533),(2577254,25556),(2578284,27261),(2579315,22150),(2580346,22150),(2581328,26922)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt254) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2581328 : Span ⟨2581328, 41268442231018860, 41275463178352986⟩ ⟨2589520, 41400974051276400, 41408000543979177⟩ :=
  span_trace (rows := [(2582360,26241),(2583392,24197),(2584425,24198),(2585458,23176),(2586492,21472),(2587526,24540),(2588561,25223),(2589520,22156)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt254) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2589520 : Span ⟨2589520, 41400974051276400, 41408000543979177⟩ ⟨2597712, 41532352474626420, 41539384512696184⟩ :=
  span_trace (rows := [(2590555,24883),(2591591,20793),(2592627,23180),(2593664,23181),(2594701,24204),(2595738,27614),(2596776,23183),(2597712,22501)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt254) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2597712 : Span ⟨2597712, 41532352474626420, 41539384512696184⟩ ⟨2605904, 41659504779619980, 41666542363050634⟩ :=
  span_trace (rows := [(2598751,23525),(2599790,23866),(2600829,23185),(2601869,23186),(2602909,23186),(2603950,23187),(2604991,22847),(2605904,20460)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt255) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span025 : Span ⟨2507600, 40083081534440340, 40090047721437053⟩ ⟨2605904, 41659504779619980, 41666542363050634⟩ :=
  (span_trans (span_trans (span_trans cert2507600 (span_trans cert2515792 cert2523984)) (span_trans cert2532176 (span_trans cert2540368 cert2548560))) (span_trans (span_trans cert2556752 (span_trans cert2564944 cert2573136)) (span_trans cert2581328 (span_trans cert2589520 cert2597712))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2605904 : Span ⟨2605904, 41659504779619980, 41666542363050634⟩ ⟨2614096, 41789047749237360, 41796090878032353⟩ :=
  span_trace (rows := [(2606946,22848),(2607988,21143),(2609031,25577),(2610074,22508),(2611118,26261),(2612162,23192),(2613206,25580),(2614096,19782)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt255) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2614096 : Span ⟨2614096, 41789047749237360, 41796090878032353⟩ ⟨2622288, 41919326841159900, 41926375515320294⟩ :=
  span_trace (rows := [(2615141,25581),(2616187,26605),(2617233,24900),(2618279,25583),(2619326,21491),(2620373,23197),(2621421,21492),(2622288,19104)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt256) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2622288 : Span ⟨2622288, 41919326841159900, 41926375515320294⟩ ⟨2630480, 42050817554353080, 42057871773880623⟩ :=
  span_trace (rows := [(2623336,25587),(2624385,26270),(2625434,23200),(2626484,22177),(2627534,24225),(2628585,21837),(2629636,24226),(2630480,22179)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt256) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2630480 : Span ⟨2630480, 42050817554353080, 42057871773880623⟩ ⟨2638672, 42182570970327480, 42189630735222551⟩ :=
  span_trace (rows := [(2631532,27640),(2632584,26958),(2633637,26617),(2634690,21840),(2635743,21500),(2636797,25254),(2637851,23207),(2638672,17064)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt256) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2638672 : Span ⟨2638672, 42182570970327480, 42189630735222551⟩ ⟨2646864, 42315298951236960, 42322364261500965⟩ :=
  span_trace (rows := [(2639727,23550),(2640782,23892),(2641838,28329),(2642894,22869),(2643951,25600),(2645008,23553),(2646066,30039),(2646864,13654)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt257) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2646864 : Span ⟨2646864, 42315298951236960, 42322364261500965⟩ ⟨2655056, 42449001497081520, 42456072352715865⟩ :=
  span_trace (rows := [(2647922,26286),(2648981,25945),(2650040,24239),(2651100,24239),(2652160,26971),(2653220,21168),(2654281,24924),(2655056,19120)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt257) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2655056 : Span ⟨2655056, 42449001497081520, 42456072352715865⟩ ⟨2663248, 42580127614858020, 42587204015858988⟩ :=
  span_trace (rows := [(2656118,25608),(2657180,27316),(2658242,23561),(2659305,26976),(2660368,22879),(2661432,24587),(2662496,22539),(2663248,15709)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt258) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2663248 : Span ⟨2663248, 42580127614858020, 42587204015858988⟩ ⟨2671440, 42707494102330200, 42714576048692367⟩ :=
  span_trace (rows := [(2664313,26980),(2665378,29030),(2666444,22200),(2667510,23225),(2668577,24250),(2669644,23226),(2670711,19811),(2671440,15029)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt258) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2671440 : Span ⟨2671440, 42707494102330200, 42714576048692367⟩ ⟨2679632, 42839622510928980, 42846710002659216⟩ :=
  span_trace (rows := [(2672508,25960),(2673577,22887),(2674646,26303),(2675715,23913),(2676785,27671),(2677855,22548),(2678926,22890),(2679632,18449)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt258) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2679632 : Span ⟨2679632, 42839622510928980, 42846710002659216⟩ ⟨2687824, 42971540895932220, 42978633933030222⟩ :=
  span_trace (rows := [(2680703,24599),(2681775,23916),(2682847,24600),(2683920,25968),(2684993,24602),(2686066,25969),(2687140,23578),(2687824,17086)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt259) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2687824 : Span ⟨2687824, 42971540895932220, 42978633933030222⟩ ⟨2696016, 43104908651688840, 43112007234156699⟩ :=
  span_trace (rows := [(2688899,23921),(2689974,26314),(2691049,26314),(2692125,23923),(2693201,24265),(2694278,26658),(2695355,25975),(2696016,15039)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt259) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2696016 : Span ⟨2696016, 43104908651688840, 43112007234156699⟩ ⟨2704208, 43234749674593620, 43241853802426248⟩ :=
  span_trace (rows := [(2697094,23926),(2698172,27003),(2699251,23927),(2700330,27004),(2701410,24270),(2702490,23929),(2703570,20853),(2704208,16409)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt260) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span026 : Span ⟨2605904, 41659504779619980, 41666542363050634⟩ ⟨2704208, 43234749674593620, 43241853802426248⟩ :=
  (span_trans (span_trans (span_trans cert2605904 (span_trans cert2614096 cert2622288)) (span_trans cert2630480 (span_trans cert2638672 cert2646864))) (span_trans (span_trans cert2655056 (span_trans cert2663248 cert2671440)) (span_trans cert2679632 (span_trans cert2687824 cert2696016))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2704208 : Span ⟨2704208, 43234749674593620, 43241853802426248⟩ ⟨2712400, 43368883357984140, 43375993031187730⟩ :=
  span_trace (rows := [(2705289,28375),(2706371,25641),(2707453,24274),(2708535,25300),(2709618,25985),(2710701,24618),(2711785,24276),(2712400,15045)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt260) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2712400 : Span ⟨2712400, 43368883357984140, 43375993031187730⟩ ⟨2720592, 43503044074114680, 43510159292689271⟩ :=
  span_trace (rows := [(2713484,25303),(2714569,24962),(2715654,27356),(2716740,23254),(2717826,26674),(2718913,29069),(2720000,25649),(2720592,11286)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt260) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2720592 : Span ⟨2720592, 43503044074114680, 43510159292689271⟩ ⟨2728784, 43627748183268480, 43634868947200429⟩ :=
  span_trace (rows := [(2721680,23256),(2722768,21547),(2723857,28730),(2724946,23942),(2726035,22233),(2727125,24628),(2728215,22234),(2728784,13340)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt261) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2728784 : Span ⟨2728784, 43627748183268480, 43634868947200429⟩ ⟨2736976, 43754612139035160, 43761738448327583⟩ :=
  span_trace (rows := [(2729875,27366),(2730966,22920),(2732058,27710),(2733150,24973),(2734243,24290),(2735336,22922),(2736430,22581),(2736976,10264)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt261) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2736976 : Span ⟨2736976, 43754612139035160, 43761738448327583⟩ ⟨2745168, 43888853953385760, 43895985808049301⟩ :=
  span_trace (rows := [(2738070,24634),(2739165,25319),(2740260,27715),(2741356,26005),(2742452,26348),(2743548,26691),(2744645,26692),(2745168,10266)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt261) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2745168 : Span ⟨2745168, 43888853953385760, 43895985808049301⟩ ⟨2753360, 44017429289539860, 44024566689566344⟩ :=
  span_trace (rows := [(2746266,23613),(2747364,27036),(2748462,25667),(2749561,22588),(2750660,23273),(2751760,25327),(2752860,27381),(2753360,10610)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt262) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2753360 : Span ⟨2753360, 44017429289539860, 44024566689566344⟩ ⟨2761552, 44148878413902240, 44156021359295813⟩ :=
  span_trace (rows := [(2754461,23275),(2755562,24987),(2756664,26015),(2757766,25673),(2758869,23962),(2759972,27729),(2761075,24991),(2761552,13009)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt262) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2761552 : Span ⟨2761552, 44148878413902240, 44156021359295813⟩ ⟨2769744, 44282252407983480, 44289400898746919⟩ :=
  span_trace (rows := [(2762656,27388),(2763761,25677),(2764866,23281),(2765971,27733),(2767077,24652),(2768183,24310),(2769290,29105),(2769744,10272)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt263) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2769744 : Span ⟨2769744, 44282252407983480, 44289400898746919⟩ ⟨2777936, 44410905376621740, 44418059412748234⟩ :=
  span_trace (rows := [(2770851,21230),(2771959,28079),(2773067,24655),(2774176,26026),(2775285,26712),(2776395,23288),(2777505,25343),(2777936,10274)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt263) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2777936 : Span ⟨2777936, 44410905376621740, 44418059412748234⟩ ⟨2786128, 44541958020797160, 44549117602290171⟩ :=
  span_trace (rows := [(2779047,25002),(2780158,25345),(2781270,25003),(2782382,26031),(2783494,23634),(2784607,29458),(2785720,26033),(2786128,8563)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt263) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2786128 : Span ⟨2786128, 44541958020797160, 44549117602290171⟩ ⟨2794320, 44670662282326740, 44677827409182880⟩ :=
  span_trace (rows := [(2787242,26377),(2788356,24322),(2789471,23295),(2790586,23981),(2791702,26037),(2792818,26723),(2793935,24668),(2794320,10278)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt264) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2794320 : Span ⟨2794320, 44670662282326740, 44677827409182880⟩ ⟨2802512, 44802241718358960, 44809412390582377⟩ :=
  span_trace (rows := [(2795437,25697),(2796555,22614),(2797673,25355),(2798792,27069),(2799911,29469),(2801030,26728),(2802150,25358),(2802512,7539)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt264) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span027 : Span ⟨2704208, 43234749674593620, 43241853802426248⟩ ⟨2802512, 44802241718358960, 44809412390582377⟩ :=
  (span_trans (span_trans (span_trans cert2704208 (span_trans cert2712400 cert2720592)) (span_trans cert2728784 (span_trans cert2736976 cert2745168))) (span_trans (span_trans cert2753360 (span_trans cert2761552 cert2769744)) (span_trans cert2777936 (span_trans cert2786128 cert2794320))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2802512 : Span ⟨2802512, 44802241718358960, 44809412390582377⟩ ⟨2810704, 44939311573203960, 44946487790802575⟩ :=
  span_trace (rows := [(2803633,26387),(2804754,30158),(2805875,25703),(2806997,26047),(2808119,22963),(2809242,27762),(2810365,30847),(2810704,7883)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt265) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2810704 : Span ⟨2810704, 44939311573203960, 44946487790802575⟩ ⟨2818896, 45073556160143280, 45080737923113017⟩ :=
  span_trace (rows := [(2811828,27421),(2812952,27421),(2814077,28793),(2815202,24681),(2816328,25710),(2817454,25710),(2818580,27768),(2818896,6170)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt265) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2818896 : Span ⟨2818896, 45073556160143280, 45080737923113017⟩ ⟨2827088, 45205925783960700, 45213113092298854⟩ :=
  span_trace (rows := [(2820023,27769),(2821151,28112),(2822279,26056),(2823407,26400),(2824536,27429),(2825665,25030),(2826795,24344),(2827088,5829)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt265) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2827088 : Span ⟨2827088, 45205925783960700, 45213113092298854⟩ ⟨2835280, 45340699242198360, 45347892095908399⟩ :=
  span_trace (rows := [(2828218,21602),(2829349,26403),(2830480,27433),(2831612,25719),(2832744,27777),(2833877,30865),(2835010,28122),(2835280,6516)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt262) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2835280 : Span ⟨2835280, 45340699242198360, 45347892095908399⟩ ⟨2843472, 45474071156838060, 45481269555917962⟩ :=
  span_trace (rows := [(2836414,25722),(2837548,28809),(2838683,27095),(2839818,24009),(2840953,26068),(2842089,25382),(2843225,30185),(2843472,5145)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt263) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2843472 : Span ⟨2843472, 45474071156838060, 45481269555917962⟩ ⟨2851664, 45603901782535140, 45611105726979796⟩ :=
  span_trace (rows := [(2844609,25041),(2845746,23326),(2846884,25728),(2848022,26072),(2849161,29503),(2850300,26073),(2851440,26074),(2851664,5489)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt263) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2851664 : Span ⟨2851664, 45603901782535140, 45611105726979796⟩ ⟨2859856, 45730665925107900, 45737875414912886⟩ :=
  span_trace (rows := [(2852804,24016),(2853945,27791),(2855086,26076),(2856228,26420),(2857370,22990),(2858512,27451),(2859655,23677),(2859856,4461)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt264) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2859856 : Span ⟨2859856, 45730665925107900, 45737875414912886⟩ ⟨2868048, 45865543355422560, 45872758390599581⟩ :=
  span_trace (rows := [(2860999,26423),(2862143,27797),(2863287,24709),(2864432,28141),(2865577,25740),(2866723,29859),(2867869,26427),(2868048,5491)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt264) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2868048 : Span ⟨2868048, 45865543355422560, 45872758390599581⟩ ⟨2876240, 45989977137176160, 45997197717710149⟩ :=
  span_trace (rows := [(2869195,23339),(2870342,22653),(2871490,27459),(2872638,25744),(2873787,29521),(2874936,24715),(2876085,23000),(2876240,3089)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt264) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2876240 : Span ⟨2876240, 45989977137176160, 45997197717710149⟩ ⟨2884432, 46119194327618940, 46126420453516798⟩ :=
  span_trace (rows := [(2877390,28150),(2878540,23001),(2879691,25748),(2880842,27465),(2881994,26436),(2883146,27810),(2884299,24721),(2884432,3090)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt265) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2884432 : Span ⟨2884432, 46119194327618940, 46126420453516798⟩ ⟨2892624, 46249864354551000, 46257096025814823⟩ :=
  span_trace (rows := [(2885585,28499),(2886739,26782),(2887893,27127),(2889048,25410),(2890203,28158),(2891359,27129),(2892515,23695),(2892624,1717)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt265) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2892624 : Span ⟨2892624, 46249864354551000, 46257096025814823⟩ ⟨2900816, 46381034833747020, 46388272050377530⟩ :=
  span_trace (rows := [(2893781,28847),(2894938,25414),(2896095,25071),(2897253,27819),(2898411,22668),(2899570,27134),(2900729,29539),(2900816,2747)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt265) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span028 : Span ⟨2802512, 44802241718358960, 44809412390582377⟩ ⟨2900816, 46381034833747020, 46388272050377530⟩ :=
  (span_trans (span_trans (span_trans cert2802512 (span_trans cert2810704 cert2818896)) (span_trans cert2827088 (span_trans cert2835280 cert2843472))) (span_trans (span_trans cert2851664 (span_trans cert2859856 cert2868048)) (span_trans cert2876240 (span_trans cert2884432 cert2892624))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2900816 : Span ⟨2900816, 46381034833747020, 46388272050377530⟩ ⟨2909008, 46513181957319660, 46520424719318266⟩ :=
  span_trace (rows := [(2901976,26448),(2903136,27136),(2904297,26106),(2905458,28168),(2906620,26451),(2907782,26108),(2908945,28170),(2909008,2061)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt266) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2909008 : Span ⟨2909008, 46513181957319660, 46520424719318266⟩ ⟨2917200, 46640829862546920, 46648078169907131⟩ :=
  span_trace (rows := [(2910171,28171),(2911335,24736),(2912499,25424),(2913663,27143),(2914828,24051),(2915993,27144),(2917159,26458),(2917200,1030)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt266) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2917200 : Span ⟨2917200, 46640829862546920, 46648078169907131⟩ ⟨2925392, 46775172183238620, 46782426035970094⟩ :=
  span_trace (rows := [(2918366,27146),(2919533,29895),(2920700,29553),(2921868,23024),(2923036,30929),(2924205,24400),(2925374,28181),(2925392,687)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt267) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2925392 : Span ⟨2925392, 46775172183238620, 46782426035970094⟩ ⟨2933584, 46902154667173080, 46909413372118018⟩ :=
  span_trace (rows := [(2926562,27838),(2927732,23715),(2928903,25434),(2930074,28528),(2931246,29904),(2932418,23373),(2933584,24405)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt267) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2933584 : Span ⟨2933584, 46902154667173080, 46909413372118018⟩ ⟨2941776, 47035117624976580, 47042381182143610⟩ :=
  span_trace (rows := [(2934757,27500),(2935930,28188),(2937104,29220),(2938278,28533),(2939453,29565),(2940628,25097),(2941776,23722)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt267) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2941776 : Span ⟨2941776, 47035117624976580, 47042381182143610⟩ ⟨2949968, 47164053397664280, 47171321807047592⟩ :=
  span_trace (rows := [(2942952,23723),(2944129,26474),(2945306,27850),(2946484,28882),(2947662,24069),(2948841,25445),(2949968,29572)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt268) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2949968 : Span ⟨2949968, 47164053397664280, 47171321807047592⟩ ⟨2958160, 47290391254721340, 47297664516317186⟩ :=
  span_trace (rows := [(2951147,27854),(2952327,28542),(2953507,25792),(2954688,26824),(2955869,26825),(2957051,23387),(2958160,23043)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt268) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2958160 : Span ⟨2958160, 47290391254721340, 47297664516317186⟩ ⟨2966352, 47425098170829720, 47432376284650174⟩ :=
  span_trace (rows := [(2959343,26139),(2960526,29924),(2961710,26485),(2962894,30269),(2964079,27518),(2965264,28895),(2966352,25111)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt268) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2966352 : Span ⟨2966352, 47425098170829720, 47432376284650174⟩ ⟨2974544, 47554106030824140, 47561388996860980⟩ :=
  span_trace (rows := [(2967538,29584),(2968725,26833),(2969912,27178),(2971099,28210),(2972287,25115),(2973475,27868),(2974544,21331)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt269) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2974544 : Span ⟨2974544, 47554106030824140, 47561388996860980⟩ ⟨2982736, 47688385968269640, 47695673786530472⟩ :=
  span_trace (rows := [(2975733,29590),(2976923,27526),(2978113,26150),(2979304,26151),(2980495,30625),(2981687,29250),(2982736,24433)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt269) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2982736 : Span ⟨2982736, 47688385968269640, 47695673786530472⟩ ⟨2990928, 47817442348566660, 47824735019043948⟩ :=
  span_trace (rows := [(2983929,28563),(2985122,28564),(2986316,28220),(2987510,27533),(2988705,26501),(2989900,23404),(2990928,23404)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt270) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2990928 : Span ⟨2990928, 47817442348566660, 47824735019043948⟩ ⟨2999120, 47952487520498880, 47959785043201264⟩ :=
  span_trace (rows := [(2992124,28568),(2993320,28225),(2994517,27537),(2995714,28226),(2996912,27538),(2998110,29949),(2999120,24786)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt270) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span029 : Span ⟨2900816, 46381034833747020, 46388272050377530⟩ ⟨2999120, 47952487520498880, 47959785043201264⟩ :=
  (span_trans (span_trans (span_trans cert2900816 (span_trans cert2909008 cert2917200)) (span_trans cert2925392 (span_trans cert2933584 cert2941776))) (span_trans (span_trans cert2949968 (span_trans cert2958160 cert2966352)) (span_trans cert2974544 (span_trans cert2982736 cert2990928))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert2999120 : Span ⟨2999120, 47952487520498880, 47959785043201264⟩ ⟨3007312, 48083023076878020, 48090325451798994⟩ :=
  span_trace (rows := [(3000319,26508),(3001519,26853),(3002719,28231),(3003920,30641),(3005121,27199),(3006323,26511),(3007312,22380)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt270) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3007312 : Span ⟨3007312, 48083023076878020, 48090325451798994⟩ ⟨3015504, 48214775106558060, 48222082333699379⟩ :=
  span_trace (rows := [(3008514,28923),(3009717,26513),(3010920,26514),(3012124,32024),(3013328,28237),(3014533,25483),(3015504,22384)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt271) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3015504 : Span ⟨3015504, 48214775106558060, 48222082333699379⟩ ⟨3023696, 48342253883873400, 48349565963228899⟩ :=
  span_trace (rows := [(3016710,26517),(3017916,27896),(3019123,24108),(3020330,27897),(3021538,28931),(3022746,26176),(3023696,22388)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt271) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3023696 : Span ⟨3023696, 48342253883873400, 48349565963228899⟩ ⟨3031888, 48471905677598040, 48479222609170854⟩ :=
  span_trace (rows := [(3024905,26867),(3026114,27556),(3027324,29968),(3028534,28247),(3029745,25147),(3030956,29282),(3031888,19981)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt271) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3031888 : Span ⟨3031888, 48471905677598040, 48479222609170854⟩ ⟨3040080, 48599670031551540, 48606991815338946⟩ :=
  span_trace (rows := [(3033100,29283),(3034313,27561),(3035526,26184),(3036740,25496),(3037954,29286),(3039169,28253),(3040080,18262)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt272) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3040080 : Span ⟨3040080, 48599670031551540, 48606991815338946⟩ ⟨3048272, 48732712008133560, 48740038644143172⟩ :=
  span_trace (rows := [(3041296,27910),(3042512,30323),(3043729,30668),(3044946,27912),(3046163,26535),(3047381,27569),(3048272,21022)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt272) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3048272 : Span ⟨3048272, 48732712008133560, 48740038644143172⟩ ⟨3056464, 48860761245578040, 48868092733802655⟩ :=
  span_trace (rows := [(3049491,25503),(3050710,27916),(3051930,26538),(3053150,29296),(3054371,29641),(3055592,26195),(3056464,19647)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt273) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3056464 : Span ⟨3056464, 48860761245578040, 48868092733802655⟩ ⟨3064656, 48988594914249540, 48995931254688847⟩ :=
  span_trace (rows := [(3057686,26541),(3058909,29989),(3060132,25164),(3061356,31025),(3062580,29992),(3063805,25511),(3064656,16203)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt273) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3064656 : Span ⟨3064656, 48988594914249540, 48995931254688847⟩ ⟨3072848, 49122187942839660, 49129529135501968⟩ :=
  span_trace (rows := [(3065881,27236),(3067107,27236),(3068333,29995),(3069560,29307),(3070787,28963),(3072015,31722),(3072848,18275)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt273) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3072848 : Span ⟨3072848, 49122187942839660, 49129529135501968⟩ ⟨3081040, 49258672781464740, 49266018826354221⟩ :=
  span_trace (rows := [(3074077,29654),(3075306,32414),(3076536,28966),(3077766,28622),(3078997,29313),(3080228,26210),(3081040,21727)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt274) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3081040 : Span ⟨3081040, 49258672781464740, 49266018826354221⟩ ⟨3089232, 49391117265177600, 49398468162288425⟩ :=
  span_trace (rows := [(3082272,28280),(3083504,26901),(3084737,27247),(3085970,29662),(3087204,27593),(3088438,31388),(3089232,20006)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt274) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3089232 : Span ⟨3089232, 49391117265177600, 49398468162288425⟩ ⟨3097424, 49523346180117480, 49530701929449338⟩ :=
  span_trace (rows := [(3090467,30355),(3091703,29321),(3092939,28287),(3094176,30012),(3095413,24148),(3096651,33119),(3097424,15524)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt274) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span030 : Span ⟨2999120, 47952487520498880, 47959785043201264⟩ ⟨3097424, 49523346180117480, 49530701929449338⟩ :=
  (span_trans (span_trans (span_trans cert2999120 (span_trans cert3007312 cert3015504)) (span_trans cert3023696 (span_trans cert3031888 cert3040080))) (span_trans (span_trans cert3048272 (span_trans cert3056464 cert3064656)) (span_trans cert3072848 (span_trans cert3081040 cert3089232))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3097424 : Span ⟨3097424, 49523346180117480, 49530701929449338⟩ ⟨3105616, 49650338368112460, 49657698969657796⟩ :=
  span_trace (rows := [(3098662,24840),(3099901,27256),(3101140,21736),(3102380,31398),(3103620,32779),(3104861,27949),(3105616,17253)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt275) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3105616 : Span ⟨3105616, 49650338368112460, 49657698969657796⟩ ⟨3113808, 49780939080326520, 49788304534090540⟩ :=
  span_trace (rows := [(3106858,29675),(3108100,28986),(3109343,29332),(3110586,29333),(3111830,29678),(3113074,24848),(3113808,16565)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt275) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3113808 : Span ⟨3113808, 49780939080326520, 49788304534090540⟩ ⟨3122000, 49916826426082440, 49924196732072771⟩ :=
  span_trace (rows := [(3115053,30371),(3116299,29681),(3117545,29682),(3118792,33480),(3120039,26922),(3121287,30720),(3122000,15188)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt272) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3122000 : Span ⟨3122000, 49916826426082440, 49924196732072771⟩ ⟨3130192, 50046515649754800, 50053890807962500⟩ :=
  span_trace (rows := [(3123248,29686),(3124497,27270),(3125746,25545),(3126996,28307),(3128246,31760),(3129497,27618),(3130192,16916)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt272) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3130192 : Span ⟨3130192, 50046515649754800, 50053890807962500⟩ ⟨3138384, 50174791546327140, 50182171556750170⟩ :=
  span_trace (rows := [(3131444,33143),(3132696,24858),(3133949,30383),(3135202,27967),(3136456,29004),(3137710,26587),(3138384,13121)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt273) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3138384 : Span ⟨3138384, 50174791546327140, 50182171556750170⟩ ⟨3146576, 50304766346637660, 50312151209278471⟩ :=
  span_trace (rows := [(3139639,31423),(3140894,27625),(3142150,25899),(3143406,32461),(3144663,26246),(3145920,30391),(3146576,13469)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt273) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3146576 : Span ⟨3146576, 50304766346637660, 50312151209278471⟩ ⟨3154768, 50441705889812820, 50449095604681460⟩ :=
  span_trace (rows := [(3147834,28665),(3149093,31774),(3150352,29012),(3151612,28668),(3152872,32122),(3154133,31087),(3154768,16234)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt274) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3154768 : Span ⟨3154768, 50441705889812820, 50449095604681460⟩ ⟨3162960, 50566696961899140, 50574091528978371⟩ :=
  span_trace (rows := [(3156029,26252),(3157291,32471),(3158553,26599),(3159816,27291),(3161079,28673),(3162343,23837),(3162960,15201)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt274) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3162960 : Span ⟨3162960, 50566696961899140, 50574091528978371⟩ ⟨3171152, 50702006222906940, 50709405642211648⟩ :=
  span_trace (rows := [(3164225,31439),(3165490,30403),(3166756,35241),(3168022,28677),(3169289,24186),(3170556,30752),(3171152,14512)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt274) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3171152 : Span ⟨3171152, 50702006222906940, 50709405642211648⟩ ⟨3179344, 50833029061753620, 50840433333277621⟩ :=
  span_trace (rows := [(3172420,32136),(3173688,30754),(3174957,28682),(3176226,27646),(3177496,26955),(3178766,29721),(3179344,13132)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt275) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3179344 : Span ⟨3179344, 50833029061753620, 50840433333277621⟩ ⟨3187536, 50964792874935720, 50972201998680083⟩ :=
  span_trace (rows := [(3180615,25575),(3181887,31105),(3183159,32143),(3184432,31452),(3185705,26614),(3186979,31454),(3187536,11752)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt275) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3187536 : Span ⟨3187536, 50964792874935720, 50972201998680083⟩ ⟨3195728, 51098735942851740, 51106149918819609⟩ :=
  span_trace (rows := [(3188811,30418),(3190086,32493),(3191362,28000),(3192638,30421),(3193915,30767),(3195192,29040),(3195728,12100)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt275) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span031 : Span ⟨3097424, 49523346180117480, 49530701929449338⟩ ⟨3195728, 51098735942851740, 51106149918819609⟩ :=
  (span_trans (span_trans (span_trans cert3097424 (span_trans cert3105616 cert3113808)) (span_trans cert3122000 (span_trans cert3130192 cert3138384))) (span_trans (span_trans cert3146576 (span_trans cert3154768 cert3162960)) (span_trans cert3171152 (span_trans cert3179344 cert3187536))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3195728 : Span ⟨3195728, 51098735942851740, 51106149918819609⟩ ⟨3203920, 51237255861597300, 51244674689795278⟩ :=
  span_trace (rows := [(3197006,30769),(3198284,29387),(3199563,30771),(3200842,33192),(3202122,30081),(3203402,31811),(3203920,13831)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt276) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3203920 : Span ⟨3203920, 51237255861597300, 51244674689795278⟩ ⟨3212112, 51370527269895900, 51377950950316415⟩ :=
  span_trace (rows := [(3205201,25242),(3206483,28355),(3207765,33543),(3209048,30431),(3210331,31124),(3211615,30779),(3212112,12796)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt276) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3212112 : Span ⟨3212112, 51370527269895900, 51377950950316415⟩ ⟨3220304, 51499984289262960, 51507412821900509⟩ :=
  span_trace (rows := [(3213396,26284),(3214681,29743),(3215966,30090),(3217252,31820),(3218538,30783),(3219825,25941),(3220304,12106)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt276) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3220304 : Span ⟨3220304, 51499984289262960, 51507412821900509⟩ ⟨3228496, 51632581265355420, 51640014650214533⟩ :=
  span_trace (rows := [(3221592,31823),(3222880,27673),(3224169,31133),(3225458,30442),(3226748,27675),(3228038,31135),(3228496,11416)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt277) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3228496 : Span ⟨3228496, 51632581265355420, 51640014650214533⟩ ⟨3236688, 51766159044707580, 51773597281789672⟩ :=
  span_trace (rows := [(3229787,30098),(3231078,26985),(3232370,29408),(3233662,33215),(3234955,29756),(3236248,30794),(3236688,12456)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt277) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3236688 : Span ⟨3236688, 51766159044707580, 51773597281789672⟩ ⟨3244880, 51894480688993800, 51901923778291288⟩ :=
  span_trace (rows := [(3237982,30449),(3239277,31834),(3240572,29067),(3241868,27337),(3243164,28376),(3244461,29761),(3244880,8305)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt277) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3244880 : Span ⟨3244880, 51894480688993800, 51901923778291288⟩ ⟨3253072, 52025945062594140, 52033393004111558⟩ :=
  span_trace (rows := [(3246177,30455),(3247475,31494),(3248773,29764),(3250072,27688),(3251372,30804),(3252672,30459),(3253072,8999)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt278) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3253072 : Span ⟨3253072, 52025945062594140, 52033393004111558⟩ ⟨3261264, 52158869897302740, 52166322691042195⟩ :=
  span_trace (rows := [(3254373,28729),(3255674,28384),(3256976,30461),(3258278,30808),(3259581,29078),(3260884,35310),(3261264,9000)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt278) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3261264 : Span ⟨3261264, 52158869897302740, 52166322691042195⟩ ⟨3269456, 52289657759255400, 52297115405213809⟩ :=
  span_trace (rows := [(3262568,28041),(3263873,29081),(3265178,30466),(3266484,32545),(3267790,29776),(3269097,31161),(3269456,7617)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt279) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3269456 : Span ⟨3269456, 52289657759255400, 52297115405213809⟩ ⟨3277648, 52422387819606420, 52429850317786585⟩ :=
  span_trace (rows := [(3270763,29431),(3272071,28739),(3273379,30125),(3274688,28741),(3275997,33244),(3277307,31513),(3277648,9696)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt279) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3277648 : Span ⟨3277648, 52422387819606420, 52429850317786585⟩ ⟨3285840, 52549858279155600, 52557325629549933⟩ :=
  span_trace (rows := [(3278959,33245),(3280270,22857),(3281582,33940),(3282894,26321),(3284207,33249),(3285520,28401),(3285840,5888)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt279) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3285840 : Span ⟨3285840, 52549858279155600, 52557325629549933⟩ ⟨3294032, 52682151656783220, 52689623859398679⟩ :=
  span_trace (rows := [(3287154,33251),(3288468,28749),(3289783,31521),(3291098,31868),(3292414,32562),(3293730,25634),(3294032,7274)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt280) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span032 : Span ⟨3195728, 51098735942851740, 51106149918819609⟩ ⟨3294032, 52682151656783220, 52689623859398679⟩ :=
  (span_trans (span_trans (span_trans cert3195728 (span_trans cert3203920 cert3212112)) (span_trans cert3220304 (span_trans cert3228496 cert3236688))) (span_trans (span_trans cert3244880 (span_trans cert3253072 cert3261264)) (span_trans cert3269456 (span_trans cert3277648 cert3285840))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3294032 : Span ⟨3294032, 52682151656783220, 52689623859398679⟩ ⟨3302224, 52808944218390360, 52816421273219009⟩ :=
  span_trace (rows := [(3295349,29446),(3296667,29793),(3297985,32912),(3299304,29448),(3300623,24945),(3301943,28410),(3302224,7969)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt280) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3302224 : Span ⟨3302224, 52808944218390360, 52816421273219009⟩ ⟨3310416, 52941762308433240, 52949244215483772⟩ :=
  span_trace (rows := [(3303544,28758),(3304865,29105),(3306186,33264),(3307508,31186),(3308831,30493),(3310154,33266),(3310416,5544)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt280) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3310416 : Span ⟨3310416, 52941762308433240, 52949244215483772⟩ ⟨3318608, 53072920310980020, 53080407070250040⟩ :=
  span_trace (rows := [(3311740,30495),(3313064,30843),(3314389,31536),(3315714,31191),(3317040,32231),(3318366,27727),(3318608,5198)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt281) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3318608 : Span ⟨3318608, 53072920310980020, 53080407070250040⟩ ⟨3326800, 53205060503080860, 53212552114571785⟩ :=
  span_trace (rows := [(3319935,28767),(3321262,28768),(3322590,33621),(3323919,26690),(3325248,35356),(3326578,32237),(3326800,5199)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt281) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3326800 : Span ⟨3326800, 53205060503080860, 53212552114571785⟩ ⟨3334992, 53331935549202420, 53339432012906654⟩ :=
  span_trace (rows := [(3328130,28772),(3329461,32239),(3330792,29813),(3332124,29121),(3333456,30855),(3334789,27042),(3334992,5200)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt281) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3334992 : Span ⟨3334992, 53331935549202420, 53339432012906654⟩ ⟨3343184, 53466522550848660, 53474023866777329⟩ :=
  span_trace (rows := [(3336325,29470),(3337659,31204),(3338994,31899),(3340329,30513),(3341665,34674),(3343001,33288),(3343184,3120)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt282) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3343184 : Span ⟨3343184, 53466522550848660, 53474023866777329⟩ ⟨3351376, 53596805108507100, 53604311276653994⟩ :=
  span_trace (rows := [(3344521,30862),(3345858,27742),(3347196,28436),(3348534,32945),(3349873,33640),(3351212,30172),(3351376,4161)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt282) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3351376 : Span ⟨3351376, 53596805108507100, 53604311276653994⟩ ⟨3359568, 53717732951824260, 53725243972175883⟩ :=
  span_trace (rows := [(3352716,25665),(3354057,29827),(3355398,30522),(3356740,29135),(3358082,30177),(3359425,26015),(3359568,3121)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt282) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3359568 : Span ⟨3359568, 53717732951824260, 53725243972175883⟩ ⟨3367760, 53851425100461120, 53858940973035887⟩ :=
  span_trace (rows := [(3360911,31219),(3362255,29832),(3363599,26364),(3364944,34344),(3366289,37120),(3367635,30876),(3367760,3122)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3367760 : Span ⟨3367760, 53851425100461120, 53858940973035887⟩ ⟨3375952, 53982492993874500, 53990013718668625⟩ :=
  span_trace (rows := [(3369107,32612),(3370454,32613),(3371802,31226),(3373150,29839),(3374499,28451),(3375848,33657),(3375952,693)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3375952 : Span ⟨3375952, 53982492993874500, 53990013718668625⟩ ⟨3384144, 54113581681703280, 54121107258716793⟩ :=
  span_trace (rows := [(3377302,34005),(3378652,34700),(3380003,28455),(3381355,30190),(3382707,30885),(3384060,29845),(3384144,1041)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3384144 : Span ⟨3384144, 54113581681703280, 54121107258716793⟩ ⟨3392336, 54248299688166540, 54255830117404677⟩ :=
  span_trace (rows := [(3385497,34010),(3386851,31235),(3388205,36095),(3389560,30195),(3390915,30543),(3392271,31585),(3392336,694)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt284) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span033 : Span ⟨3294032, 52682151656783220, 52689623859398679⟩ ⟨3392336, 54248299688166540, 54255830117404677⟩ :=
  (span_trans (span_trans (span_trans cert3294032 (span_trans cert3302224 cert3310416)) (span_trans cert3318608 (span_trans cert3326800 cert3334992))) (span_trans (span_trans cert3343184 (span_trans cert3351376 cert3359568)) (span_trans cert3367760 (span_trans cert3375952 cert3384144))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3392336 : Span ⟨3392336, 54248299688166540, 54255830117404677⟩ ⟨3400528, 54377986832397360, 54385522113852863⟩ :=
  span_trace (rows := [(3393692,28462),(3395049,31934),(3396407,33671),(3397765,32630),(3399124,29159),(3400483,30896),(3400528,347)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt284) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3400528 : Span ⟨3400528, 54377986832397360, 54385522113852863⟩ ⟨3408720, 54511064159485560, 54518604293163320⟩ :=
  span_trace (rows := [(3401888,32633),(3403248,35411),(3404609,35412),(3405970,27775),(3407332,31247),(3408694,28818),(3408720,694)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt284) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3408720 : Span ⟨3408720, 54511064159485560, 54518604293163320⟩ ⟨3416912, 54644884540350720, 54652429526251809⟩ :=
  span_trace (rows := [(3410083,32638),(3411447,35417),(3412811,33334),(3414176,30904),(3415541,31252),(3416907,29517),(3416912,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt285) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3416912 : Span ⟨3416912, 54644884540350720, 54652429526251809⟩ ⟨3425104, 54776559630693780, 54784108775667922⟩ :=
  span_trace (rows := [(3418278,34032),(3419645,28477),(3421012,33339),(3422380,29867),(3423748,30910),(3425104,33342)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt285) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3425104 : Span ⟨3425104, 54776559630693780, 54784108775667922⟩ ⟨3433296, 54908255515452240, 54915808819499465⟩ :=
  span_trace (rows := [(3426474,31606),(3427844,33691),(3429215,30913),(3430586,28830),(3431958,32304),(3433296,32653)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt282) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3433296 : Span ⟨3433296, 54908255515452240, 54915808819499465⟩ ⟨3441488, 55043103833585340, 55050661296710196⟩ :=
  span_trace (rows := [(3434669,31959),(3436042,31265),(3437416,36477),(3438790,33698),(3440165,31962),(3441488,29184)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt282) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3441488 : Span ⟨3441488, 55043103833585340, 55050661296710196⟩ ⟨3449680, 55175564259683340, 55183125881882382⟩ :=
  span_trace (rows := [(3442864,31269),(3444241,35439),(3445618,34050),(3446996,28144),(3448374,30230),(3449680,31968)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3449680 : Span ⟨3449680, 55175564259683340, 55183125881882382⟩ ⟨3457872, 55305396964821960, 55312962746091397⟩ :=
  span_trace (rows := [(3451059,35444),(3452439,27800),(3453819,30928),(3455200,31624),(3456582,32320),(3457872,29193)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3457872 : Span ⟨3457872, 55305396964821960, 55312962746091397⟩ ⟨3466064, 55431394486613640, 55438964426947939⟩ :=
  span_trace (rows := [(3459255,30584),(3460638,29542),(3462022,30585),(3463406,31281),(3464791,28501),(3466064,31283)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3466064 : Span ⟨3466064, 55431394486613640, 55438964426947939⟩ ⟨3474256, 55561508609507340, 55569082708912440⟩ :=
  span_trace (rows := [(3467450,30241),(3468836,34761),(3470223,33371),(3471611,26767),(3472999,33025),(3474256,29550)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt284) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3474256 : Span ⟨3474256, 55561508609507340, 55569082708912440⟩ ⟨3482448, 55686581472960900, 55694159731429528⟩ :=
  span_trace (rows := [(3475645,29550),(3477035,28160),(3478425,31986),(3479816,30943),(3481207,32683),(3482448,27120)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt284) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3482448 : Span ⟨3482448, 55686581472960900, 55694159731429528⟩ ⟨3490640, 55809987317446560, 55817569734976311⟩ :=
  span_trace (rows := [(3483840,27816),(3485233,33033),(3486627,29904),(3488021,30601),(3489416,30949),(3490640,25734)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt284) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span034 : Span ⟨3392336, 54248299688166540, 54255830117404677⟩ ⟨3490640, 55809987317446560, 55817569734976311⟩ :=
  (span_trans (span_trans (span_trans cert3392336 (span_trans cert3400528 cert3408720)) (span_trans cert3416912 (span_trans cert3425104 cert3433296))) (span_trans (span_trans cert3441488 (span_trans cert3449680 cert3457872)) (span_trans cert3466064 (span_trans cert3474256 cert3482448))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3490640 : Span ⟨3490640, 55809987317446560, 55817569734976311⟩ ⟨3498832, 55942089386452500, 55949675963055920⟩ :=
  span_trace (rows := [(3492036,37210),(3493432,33386),(3494829,30952),(3496226,32344),(3497624,30606),(3498832,26085)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt285) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3498832 : Span ⟨3498832, 55942089386452500, 55949675963055920⟩ ⟨3507024, 56071560961910340, 56079151697583634⟩ :=
  span_trace (rows := [(3500231,33738),(3501631,27478),(3503031,30957),(3504432,37915),(3505833,34089),(3507024,22611)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt285) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3507024 : Span ⟨3507024, 56071560961910340, 56079151697583634⟩ ⟨3515216, 56205635034643380, 56213229929393188⟩ :=
  span_trace (rows := [(3508426,32004),(3509829,32701),(3511232,31310),(3512636,35485),(3514041,34095),(3515216,27833)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt285) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3515216 : Span ⟨3515216, 56205635034643380, 56213229929393188⟩ ⟨3523408, 56331769106429520, 56339368160244387⟩ :=
  span_trace (rows := [(3516622,29573),(3518028,28878),(3519435,33054),(3520842,33403),(3522250,31316),(3523408,25749)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt286) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3523408 : Span ⟨3523408, 56331769106429520, 56339368160244387⟩ ⟨3531600, 56459130048724260, 56466733261605956⟩ :=
  span_trace (rows := [(3524817,30622),(3526226,31319),(3527636,27491),(3529047,33756),(3530458,30277),(3531600,30278)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt286) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3531600 : Span ⟨3531600, 56459130048724260, 56466733261605956⟩ ⟨3539792, 56587958383599060, 56595565755549702⟩ :=
  span_trace (rows := [(3533012,32367),(3534425,32716),(3535838,35153),(3537252,30977),(3538666,29238),(3539792,25409)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt286) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3539792 : Span ⟨3539792, 56587958383599060, 56595565755549702⟩ ⟨3547984, 56719218971928480, 56726830502951577⟩ :=
  span_trace (rows := [(3541207,29935),(3542623,32024),(3544040,33070),(3545457,34115),(3546875,32027),(3547984,28198)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt287) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3547984 : Span ⟨3547984, 56719218971928480, 56726830502951577⟩ ⟨3556176, 56847121262170800, 56854736952261507⟩ :=
  span_trace (rows := [(3549403,30636),(3550822,31333),(3552242,32030),(3553662,31683),(3555083,33077),(3556176,25765)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt287) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3556176 : Span ⟨3556176, 56847121262170800, 56854736952261507⟩ ⟨3564368, 56978180837818020, 56985800686980892⟩ :=
  span_trace (rows := [(3557598,33426),(3559021,33775),(3560444,33428),(3561868,31340),(3563292,32037),(3564368,25073)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt287) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3564368 : Span ⟨3564368, 56978180837818020, 56985800686980892⟩ ⟨3572560, 57112880129307420, 57120504137547708⟩ :=
  span_trace (rows := [(3565793,36217),(3567219,30994),(3568645,36219),(3570072,33782),(3571500,33783),(3572560,23335)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt288) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3572560 : Span ⟨3572560, 57112880129307420, 57120504137547708⟩ ⟨3580752, 57239150751088020, 57246778918393564⟩ :=
  span_trace (rows := [(3573989,30302),(3575418,29954),(3576848,35528),(3578278,33091),(3579709,29608),(3580752,23687)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt288) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3580752 : Span ⟨3580752, 57239150751088020, 57246778918393564⟩ ⟨3588944, 57373892324555400, 57381524650938421⟩ :=
  span_trace (rows := [(3582184,33441),(3583616,31004),(3585049,34837),(3586483,32747),(3587917,38671),(3588944,23691)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt288) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span035 : Span ⟨3490640, 55809987317446560, 55817569734976311⟩ ⟨3588944, 57373892324555400, 57381524650938421⟩ :=
  (span_trans (span_trans (span_trans cert3490640 (span_trans cert3498832 cert3507024)) (span_trans cert3515216 (span_trans cert3523408 cert3531600))) (span_trans (span_trans cert3539792 (span_trans cert3547984 cert3556176)) (span_trans cert3564368 (span_trans cert3572560 cert3580752))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3588944 : Span ⟨3588944, 57373892324555400, 57381524650938421⟩ ⟨3597136, 57501650440184280, 57509286925634703⟩ :=
  span_trace (rows := [(3590379,30659),(3591815,32054),(3593251,28919),(3594688,34146),(3596125,34147),(3597136,24391)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt289) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3597136 : Span ⟨3597136, 57501650440184280, 57509286925634703⟩ ⟨3605328, 57636915339772560, 57644555984301215⟩ :=
  span_trace (rows := [(3598574,35542),(3600013,34149),(3601453,35196),(3602893,32060),(3604334,33804),(3605328,24395)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt289) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3605328 : Span ⟨3605328, 57636915339772560, 57644555984301215⟩ ⟨3613520, 57774133528114080, 57781778331723785⟩ :=
  span_trace (rows := [(3606770,33108),(3608212,36943),(3609655,35201),(3611098,33808),(3612542,35551),(3613520,23353)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt289) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3613520 : Span ⟨3613520, 57774133528114080, 57781778331723785⟩ ⟨3621712, 57906540581879220, 57914189544563034⟩ :=
  span_trace (rows := [(3614965,36250),(3616410,31371),(3617856,35904),(3619303,31373),(3620750,31374),(3621712,24751)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt290) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3621712 : Span ⟨3621712, 57906540581879220, 57914189544563034⟩ ⟨3629904, 58042108386785160, 58049761508547643⟩ :=
  span_trace (rows := [(3623160,37999),(3624609,35559),(3626058,31377),(3627508,34864),(3628959,32424),(3629904,23360)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt290) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3629904 : Span ⟨3629904, 58042108386785160, 58049761508547643⟩ ⟨3638096, 58170686495527980, 58178343776359048⟩ :=
  span_trace (rows := [(3631355,34169),(3632807,33473),(3634260,33473),(3635713,31382),(3637167,32080),(3638096,20922)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt290) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3638096 : Span ⟨3638096, 58170686495527980, 58178343776359048⟩ ⟨3646288, 58300010430636480, 58307671870537209⟩ :=
  span_trace (rows := [(3639551,33477),(3641006,33478),(3642462,34176),(3643918,33131),(3645375,30690),(3646288,21623)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt291) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3646288 : Span ⟨3646288, 58300010430636480, 58307671870537209⟩ ⟨3654480, 58422099295480140, 58429764894440092⟩ :=
  span_trace (rows := [(3647746,32784),(3649205,31041),(3650664,32437),(3652124,27555),(3653584,33136),(3654480,19184)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt291) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3654480 : Span ⟨3654480, 58422099295480140, 58429764894440092⟩ ⟨3662672, 58553394541168560, 58561064299201017⟩ :=
  span_trace (rows := [(3655941,36277),(3657403,36976),(3658865,33488),(3660328,30698),(3661792,32444),(3662672,19536)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt291) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3662672 : Span ⟨3662672, 58553394541168560, 58561064299201017⟩ ⟨3670864, 58686161338320120, 58693835255427205⟩ :=
  span_trace (rows := [(3664137,36283),(3665602,36284),(3667068,32796),(3668534,30703),(3670001,36984),(3670864,18492)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt292) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3670864 : Span ⟨3670864, 58686161338320120, 58693835255427205⟩ ⟨3679056, 58826930519664780, 58834608595858038⟩ :=
  span_trace (rows := [(3672332,35939),(3673800,36987),(3675269,31056),(3676739,37338),(3678209,39084),(3679056,22683)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt292) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3679056 : Span ⟨3679056, 58826930519664780, 58834608595858038⟩ ⟨3687248, 58954656057376200, 58962338292636813⟩ :=
  span_trace (rows := [(3680527,33850),(3681999,29664),(3683471,34201),(3684944,32457),(3686417,33505),(3687248,20592)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt292) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span036 : Span ⟨3588944, 57373892324555400, 57381524650938421⟩ ⟨3687248, 58954656057376200, 58962338292636813⟩ :=
  (span_trans (span_trans (span_trans cert3588944 (span_trans cert3597136 cert3605328)) (span_trans cert3613520 (span_trans cert3621712 cert3629904))) (span_trans (span_trans cert3638096 (span_trans cert3646288 cert3654480)) (span_trans cert3662672 (span_trans cert3670864 cert3679056))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3687248 : Span ⟨3687248, 58954656057376200, 58962338292636813⟩ ⟨3695440, 59086756046940600, 59094442441274879⟩ :=
  span_trace (rows := [(3688722,34205),(3690197,31762),(3691673,37348),(3693149,30018),(3694626,37001),(3695440,20246)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt293) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3695440 : Span ⟨3695440, 59086756046940600, 59094442441274879⟩ ⟨3703632, 59220084293307960, 59227774846717677⟩ :=
  span_trace (rows := [(3696918,37002),(3698396,33163),(3699875,36655),(3701354,33863),(3702834,33515),(3703632,18154)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt293) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3703632 : Span ⟨3703632, 59220084293307960, 59227774846717677⟩ ⟨3711824, 59348349792672600, 59356044505150451⟩ :=
  span_trace (rows := [(3705113,35611),(3706595,31073),(3708077,34915),(3709560,34566),(3711043,27933),(3711824,20950)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt293) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3711824 : Span ⟨3711824, 59348349792672600, 59356044505150451⟩ ⟨3720016, 59483170384918500, 59490869256473942⟩ :=
  span_trace (rows := [(3713308,36664),(3714793,34570),(3716278,32825),(3717764,35968),(3719251,34223),(3720016,20255)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt294) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3720016 : Span ⟨3720016, 59483170384918500, 59490869256473942⟩ ⟨3728208, 59617283273893620, 59624986304525632⟩ :=
  span_trace (rows := [(3721504,34923),(3722992,32479),(3724481,35274),(3725970,35624),(3727460,37721),(3728208,17463)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt294) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3728208 : Span ⟨3728208, 59617283273893620, 59624986304525632⟩ ⟨3736400, 59752384590747420, 59760091780457428⟩ :=
  span_trace (rows := [(3729699,38072),(3731190,36326),(3732682,35279),(3734175,32486),(3735668,33884),(3736400,18863)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt294) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3736400 : Span ⟨3736400, 59752384590747420, 59760091780457428⟩ ⟨3744592, 59878303093760580, 59886014442535336⟩ :=
  span_trace (rows := [(3737894,34933),(3739389,32489),(3740884,31441),(3742380,35984),(3743876,32491),(3744592,14324)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt295) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3744592 : Span ⟨3744592, 59878303093760580, 59886014442535336⟩ ⟨3752784, 60012716808611820, 60020432316463580⟩ :=
  span_trace (rows := [(3746089,33890),(3747587,32493),(3749086,38434),(3750585,36688),(3752085,34942),(3752784,17471)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt295) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3752784 : Span ⟨3752784, 60012716808611820, 60020432316463580⟩ ⟨3760976, 60140851303159440, 60148570970079145⟩ :=
  span_trace (rows := [(3754285,36341),(3755786,32498),(3757288,37391),(3758790,32150),(3760293,33898),(3760976,12581)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt292) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3760976 : Span ⟨3760976, 60140851303159440, 60148570970079145⟩ ⟨3769168, 60266340054921000, 60274063880904833⟩ :=
  span_trace (rows := [(3762480,30405),(3763984,32852),(3765489,32853),(3766995,34601),(3768501,35651),(3769168,14680)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt292) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3769168 : Span ⟨3769168, 60266340054921000, 60274063880904833⟩ ⟨3777360, 60396450712078800, 60404178697133429⟩ :=
  span_trace (rows := [(3770675,33905),(3772183,32857),(3773691,34256),(3775200,37053),(3776710,33908),(3777360,15731)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt293) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3777360 : Span ⟨3777360, 60396450712078800, 60404178697133429⟩ ⟨3785552, 60528760032091560, 60536492176220157⟩ :=
  span_trace (rows := [(3778870,35657),(3780381,34959),(3781893,33562),(3783405,32863),(3784918,38458),(3785552,15383)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt293) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span037 : Span ⟨3687248, 58954656057376200, 58962338292636813⟩ ⟨3785552, 60528760032091560, 60536492176220157⟩ :=
  (span_trans (span_trans (span_trans cert3687248 (span_trans cert3695440 cert3703632)) (span_trans cert3711824 (span_trans cert3720016 cert3728208))) (span_trans (span_trans cert3736400 (span_trans cert3744592 cert3752784)) (span_trans cert3760976 (span_trans cert3769168 cert3777360))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3785552 : Span ⟨3785552, 60528760032091560, 60536492176220157⟩ ⟨3793744, 60657211294900440, 60664947598097439⟩ :=
  span_trace (rows := [(3787066,35313),(3788580,34964),(3790095,32168),(3791611,34616),(3793127,37415),(3793744,10840)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt293) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3793744 : Span ⟨3793744, 60657211294900440, 60664947598097439⟩ ⟨3801936, 60789316829642280, 60797057291912953⟩ :=
  span_trace (rows := [(3795261,30422),(3796779,36718),(3798297,36369),(3799816,38468),(3801335,33923),(3801936,14688)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt293) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3801936 : Span ⟨3801936, 60789316829642280, 60797057291912953⟩ ⟨3810128, 60919017143669520, 60926761765010397⟩ :=
  span_trace (rows := [(3803456,31826),(3804977,41270),(3806498,32527),(3808020,33927),(3809543,31129),(3810128,16439)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt294) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3810128 : Span ⟨3810128, 60919017143669520, 60926761765010397⟩ ⟨3818320, 61056737170569360, 61064485950992011⟩ :=
  span_trace (rows := [(3811652,38826),(3813176,33930),(3814701,36379),(3816226,39179),(3817752,34982),(3818320,15392)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt294) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3818320 : Span ⟨3818320, 61056737170569360, 61064485950992011⟩ ⟨3826512, 61188413647206780, 61196166586702486⟩ :=
  span_trace (rows := [(3819847,33584),(3821374,37783),(3822902,38134),(3824431,33586),(3825960,38835),(3826512,8047)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt294) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3826512 : Span ⟨3826512, 61188413647206780, 61196166586702486⟩ ⟨3834704, 61318410628227060, 61326167726793398⟩ :=
  span_trace (rows := [(3828042,32889),(3829573,37788),(3831104,39189),(3832636,32891),(3834169,33592),(3834704,11197)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt295) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3834704 : Span ⟨3834704, 61318410628227060, 61326167726793398⟩ ⟨3842896, 61451822745403200, 61459584003045097⟩ :=
  span_trace (rows := [(3836237,33593),(3837771,37444),(3839306,33945),(3840841,36746),(3842377,38846),(3842896,11899)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt295) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3842896 : Span ⟨3842896, 61451822745403200, 61459584003045097⟩ ⟨3851088, 61583070163936200, 61590835580650533⟩ :=
  span_trace (rows := [(3844433,34298),(3845970,35349),(3847508,36750),(3849047,37801),(3850586,33952),(3851088,11200)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt295) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3851088 : Span ⟨3851088, 61583070163936200, 61590835580650533⟩ ⟨3859280, 61714578898956060, 61722348474743206⟩ :=
  span_trace (rows := [(3852628,33953),(3854169,36404),(3855710,32554),(3857252,36756),(3858794,36057),(3859280,14003)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt296) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3859280 : Span ⟨3859280, 61714578898956060, 61722348474743206⟩ ⟨3867472, 61841737442274240, 61849511177127923⟩ :=
  span_trace (rows := [(3860823,32907),(3862367,37109),(3863911,34660),(3865456,33960),(3867002,33611),(3867472,11204)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt296) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3867472 : Span ⟨3867472, 61841737442274240, 61849511177127923⟩ ⟨3875664, 61971582624062100, 61979360517986196⟩ :=
  span_trace (rows := [(3869018,37113),(3870565,32212),(3872113,34664),(3873661,34315),(3875210,37818),(3875664,11205)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt296) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3875664 : Span ⟨3875664, 61971582624062100, 61979360517986196⟩ ⟨3883856, 62102175711657180, 62109957764652768⟩ :=
  span_trace (rows := [(3877214,32566),(3878764,36419),(3880315,37121),(3881867,35371),(3883419,37123),(3883856,9806)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt297) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span038 : Span ⟨3785552, 60528760032091560, 60536492176220157⟩ ⟨3883856, 62102175711657180, 62109957764652768⟩ :=
  (span_trans (span_trans (span_trans cert3785552 (span_trans cert3793744 cert3801936)) (span_trans cert3810128 (span_trans cert3818320 cert3826512))) (span_trans (span_trans cert3834704 (span_trans cert3842896 cert3851088)) (span_trans cert3859280 (span_trans cert3867472 cert3875664))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3883856 : Span ⟨3883856, 62102175711657180, 62109957764652768⟩ ⟨3892048, 62234486417964300, 62242272630033858⟩ :=
  span_trace (rows := [(3885409,32921),(3886963,38526),(3888517,35725),(3890072,36076),(3891628,35727),(3892048,11909)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt297) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3892048 : Span ⟨3892048, 62234486417964300, 62242272630033858⟩ ⟨3900240, 62367299655976920, 62375090027121173⟩ :=
  span_trace (rows := [(3893604,39581),(3895161,38531),(3896719,36080),(3898277,32928),(3899836,36432),(3900240,8057)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt297) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3900240 : Span ⟨3900240, 62367299655976920, 62375090027121173⟩ ⟨3908432, 62497219004513040, 62505013534727813⟩ :=
  span_trace (rows := [(3901800,35383),(3903360,32581),(3904921,35735),(3906482,33634),(3908044,41342),(3908432,8759)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt298) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3908432 : Span ⟨3908432, 62497219004513040, 62505013534727813⟩ ⟨3916624, 62628855971761200, 62636654661048971⟩ :=
  span_trace (rows := [(3909995,37490),(3911558,38892),(3913122,33988),(3914687,33288),(3916252,37844),(3916624,8410)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt298) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3916624 : Span ⟨3916624, 62628855971761200, 62636654661048971⟩ ⟨3924816, 62760753562349040, 62768556410710185⟩ :=
  span_trace (rows := [(3918190,32238),(3919757,39248),(3921324,36095),(3922892,35395),(3924461,39602),(3924816,7710)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt298) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3924816 : Span ⟨3924816, 62760753562349040, 62768556410710185⟩ ⟨3933008, 62894855360969280, 62902662368406979⟩ :=
  span_trace (rows := [(3926385,35748),(3927955,37501),(3929526,38553),(3931097,38204),(3932669,33648),(3933008,9814)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt298) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3933008 : Span ⟨3933008, 62894855360969280, 62902662368406979⟩ ⟨3941200, 63027030903576300, 63034842070087774⟩ :=
  span_trace (rows := [(3934581,33649),(3936154,35052),(3937728,38208),(3939303,35054),(3940878,40664),(3941200,8062)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt299) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3941200 : Span ⟨3941200, 63027030903576300, 63034842070087774⟩ ⟨3949392, 63160926837484080, 63168742163071811⟩ :=
  span_trace (rows := [(3942776,33654),(3944353,37161),(3945930,35759),(3947508,38565),(3949087,39968),(3949392,8064)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt299) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3949392 : Span ⟨3949392, 63160926837484080, 63168742163071811⟩ ⟨3957584, 63287550271179300, 63295369755832796⟩ :=
  span_trace (rows := [(3950971,35061),(3952551,37166),(3954132,31206),(3955713,37168),(3957295,36117),(3957584,5961)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt299) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3957584 : Span ⟨3957584, 63287550271179300, 63295369755832796⟩ ⟨3965776, 63413461149573480, 63421284793291713⟩ :=
  span_trace (rows := [(3959167,35066),(3960750,35067),(3962334,35418),(3963918,34367),(3965503,37174),(3965776,4559)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt300) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3965776 : Span ⟨3965776, 63413461149573480, 63421284793291713⟩ ⟨3973968, 63544492999333500, 63552320802123858⟩ :=
  span_trace (rows := [(3967362,35421),(3968948,35422),(3970535,39281),(3972123,36476),(3973711,36477),(3973968,5962)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt300) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3973968 : Span ⟨3973968, 63544492999333500, 63552320802123858⟩ ⟨3982160, 63678947609868360, 63686779571735781⟩ :=
  span_trace (rows := [(3975557,38934),(3977147,37532),(3978737,38234),(3980328,34727),(3981920,39639),(3982160,4911)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt300) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span039 : Span ⟨3883856, 62102175711657180, 62109957764652768⟩ ⟨3982160, 63678947609868360, 63686779571735781⟩ :=
  (span_trans (span_trans (span_trans cert3883856 (span_trans cert3892048 cert3900240)) (span_trans cert3908432 (span_trans cert3916624 cert3924816))) (span_trans (span_trans cert3933008 (span_trans cert3941200 cert3949392)) (span_trans cert3957584 (span_trans cert3965776 cert3973968))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3982160 : Span ⟨3982160, 63678947609868360, 63686779571735781⟩ ⟨3990352, 63802478220846420, 63810314341775144⟩ :=
  span_trace (rows := [(3983752,31923),(3985345,33327),(3986939,36836),(3988533,35785),(3990128,36838),(3990352,3508)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt301) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3990352 : Span ⟨3990352, 63802478220846420, 63810314341775144⟩ ⟨3998544, 63929186218497600, 63937026498492211⟩ :=
  span_trace (rows := [(3991948,34032),(3993544,39998),(3995141,35788),(3996739,35088),(3998337,33334),(3998544,4561)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt301) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert3998544 : Span ⟨3998544, 63929186218497600, 63937026498492211⟩ ⟨4006736, 64061019346397700, 64068863785465592⟩ :=
  span_trace (rows := [(4000143,37897),(4001743,40003),(4003343,37197),(4004944,35092),(4006545,34742),(4006736,5264)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt301) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4006736 : Span ⟨4006736, 64061019346397700, 64068863785465592⟩ ⟨4014928, 64193113790784660, 64200962388926210⟩ :=
  span_trace (rows := [(4008338,40710),(4009941,35095),(4011544,38255),(4013148,34746),(4014753,37906),(4014928,3860)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt302) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4014928 : Span ⟨4014928, 64193113790784660, 64200962388926210⟩ ⟨4023120, 64325469551658480, 64333322308874065⟩ :=
  span_trace (rows := [(4016533,39311),(4018139,36153),(4019746,36505),(4021353,34400),(4022961,41070),(4023120,3510)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt302) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4023120 : Span ⟨4023120, 64325469551658480, 64333322308874065⟩ ⟨4031312, 64458085935871980, 64465942852161976⟩ :=
  span_trace (rows := [(4024729,38965),(4026338,37562),(4027948,37563),(4029559,34404),(4031170,38618),(4031312,4213)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt302) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4031312 : Span ⟨4031312, 64458085935871980, 64465942852161976⟩ ⟨4039504, 64594127853449040, 64601988928818389⟩ :=
  span_trace (rows := [(4032924,37215),(4034537,37216),(4036150,41430),(4037764,36165),(4039379,41784),(4039504,2457)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt302) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4039504 : Span ⟨4039504, 64594127853449040, 64601988928818389⟩ ⟨4047696, 64730187099705600, 64738052334154327⟩ :=
  span_trace (rows := [(4041119,37571),(4042735,39679),(4044352,35817),(4045969,40383),(4047587,40384),(4047696,2458)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt303) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4047696 : Span ⟨4047696, 64730187099705600, 64738052334154327⟩ ⟨4055888, 64857500907992100, 64865370301507588⟩ :=
  span_trace (rows := [(4049315,37576),(4050934,37928),(4052554,35120),(4054175,38633),(4055796,33014),(4055888,1404)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt303) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4055888 : Span ⟨4055888, 64857500907992100, 64865370301507588⟩ ⟨4064080, 64987996954981980, 64995870507568820⟩ :=
  span_trace (rows := [(4057510,34069),(4059133,43553),(4060756,34422),(4062380,37584),(4064004,37585),(4064080,1053)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt303) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4064080 : Span ⟨4064080, 64987996954981980, 64995870507568820⟩ ⟨4072272, 65116805188588560, 65124682900244317⟩ :=
  span_trace (rows := [(4065705,37586),(4067331,36885),(4068957,38993),(4070584,35481),(4072212,35833),(4072272,1053)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt304) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4072272 : Span ⟨4072272, 65116805188588560, 65124682900244317⟩ ⟨4080464, 65254642357361820, 65262524228099520⟩ :=
  span_trace (rows := [(4073900,42510),(4075529,38646),(4077159,36188),(4078789,42162),(4080420,37595),(4080464,1756)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt304) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span040 : Span ⟨3982160, 63678947609868360, 63686779571735781⟩ ⟨4080464, 65254642357361820, 65262524228099520⟩ :=
  (span_trans (span_trans (span_trans cert3982160 (span_trans cert3990352 cert3998544)) (span_trans cert4006736 (span_trans cert4014928 cert4023120))) (span_trans (span_trans cert4031312 (span_trans cert4039504 cert4047696)) (span_trans cert4055888 (span_trans cert4064080 cert4072272))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4080464 : Span ⟨4080464, 65254642357361820, 65262524228099520⟩ ⟨4088656, 65384947095730020, 65392833125538796⟩ :=
  span_trace (rows := [(4082096,34785),(4083728,34435),(4085361,35841),(4086995,42167),(4088629,40060),(4088656,702)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt304) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4088656 : Span ⟨4088656, 65384947095730020, 65392833125538796⟩ ⟨4096848, 65516243727712800, 65524133916594083⟩ :=
  span_trace (rows := [(4090291,36547),(4091927,36196),(4093563,39712),(4095200,39361),(4096838,37605),(4096848,0)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt305) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4096848 : Span ⟨4096848, 65516243727712800, 65524133916594083⟩ ⟨4105040, 65644632607275480, 65652526262077894⟩ :=
  span_trace (rows := [(4098486,37254),(4100125,37255),(4101765,35850),(4103405,37960),(4105040,36907)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt305) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4105040 : Span ⟨4105040, 65644632607275480, 65652526262077894⟩ ⟨4113232, 65778886898275320, 65786784019007327⟩ :=
  span_trace (rows := [(4106682,41829),(4108324,36557),(4109967,41831),(4111610,36208),(4113232,37263)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt302) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4113232 : Span ⟨4113232, 65778886898275320, 65786784019007327⟩ ⟨4121424, 65903898764777040, 65911799351425306⟩ :=
  span_trace (rows := [(4114877,34100),(4116522,39375),(4118168,36563),(4119815,31993),(4121424,38323)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt302) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4121424 : Span ⟨4121424, 65903898764777040, 65911799351425306⟩ ⟨4129616, 66034289453395560, 66042193505967845⟩ :=
  span_trace (rows := [(4123072,35159),(4124721,40435),(4126370,36568),(4128020,38327),(4129616,37625)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt302) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4129616 : Span ⟨4129616, 66034289453395560, 66042193505967845⟩ ⟨4137808, 66158115345072300, 66166022863559133⟩ :=
  span_trace (rows := [(4131267,34812),(4132919,36220),(4134572,35869),(4136225,34112),(4137808,37630)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt303) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4137808 : Span ⟨4137808, 66158115345072300, 66166022863559133⟩ ⟨4146000, 66290733808727340, 66298644793141406⟩ :=
  span_trace (rows := [(4139463,38334),(4141118,38687),(4142774,38688),(4144431,41854),(4146000,33765)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt303) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4146000 : Span ⟨4146000, 66290733808727340, 66298644793141406⟩ ⟨4154192, 66421662379557540, 66429576829896401⟩ :=
  span_trace (rows := [(4147658,34118),(4149317,40802),(4150976,42562),(4152636,36583),(4154192,34825)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt303) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4154192 : Span ⟨4154192, 66421662379557540, 66429576829896401⟩ ⟨4162384, 66559680459744780, 66567598376018664⟩ :=
  span_trace (rows := [(4155853,41862),(4157515,38697),(4159178,36235),(4160841,40458),(4162384,41866)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt304) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4162384 : Span ⟨4162384, 66559680459744780, 66567598376018664⟩ ⟨4170576, 66689667043557360, 66697588425754680⟩ :=
  span_trace (rows := [(4164048,40108),(4165713,39053),(4167379,37295),(4169045,35537),(4170576,35538)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt304) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4170576 : Span ⟨4170576, 66689667043557360, 66697588425754680⟩ ⟨4178768, 66817963734545100, 66825888582663418⟩ :=
  span_trace (rows := [(4172244,37650),(4173912,36947),(4175581,39060),(4177251,35542),(4178768,35894)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt304) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span041 : Span ⟨4080464, 65254642357361820, 65262524228099520⟩ ⟨4178768, 66817963734545100, 66825888582663418⟩ :=
  (span_trans (span_trans (span_trans cert4080464 (span_trans cert4088656 cert4096848)) (span_trans cert4105040 (span_trans cert4113232 cert4121424))) (span_trans (span_trans cert4129616 (span_trans cert4137808 cert4146000)) (span_trans cert4154192 (span_trans cert4162384 cert4170576))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4178768 : Span ⟨4178768, 66817963734545100, 66825888582663418⟩ ⟨4186960, 66952618664614980, 66960546978663469⟩ :=
  span_trace (rows := [(4180439,39062),(4182111,39767),(4183783,39065),(4185456,40473),(4186960,35899)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt305) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4186960 : Span ⟨4186960, 66952618664614980, 66960546978663469⟩ ⟨4195152, 67085583701860020, 67093515481836242⟩ :=
  span_trace (rows := [(4188634,40475),(4190309,41884),(4191985,37310),(4193661,39071),(4195152,33088)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt305) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4195152 : Span ⟨4195152, 67085583701860020, 67093515481836242⟩ ⟨4203344, 67216369484371140, 67224304730271951⟩ :=
  span_trace (rows := [(4196830,38016),(4198508,36961),(4200187,39427),(4201867,40132),(4203344,34148)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt305) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4203344 : Span ⟨4203344, 67216369484371140, 67224304730271951⟩ ⟨4211536, 67349367792680820, 67357306504509412⟩ :=
  span_trace (rows := [(4205025,37669),(4206707,44007),(4208389,38023),(4210072,38729),(4211536,33448)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt305) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4211536 : Span ⟨4211536, 67349367792680820, 67357306504509412⟩ ⟨4219728, 67477258299421080, 67485200477170084⟩ :=
  span_trace (rows := [(4213220,40843),(4214905,35562),(4216590,37324),(4218276,39086),(4219728,31692)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt306) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4219728 : Span ⟨4219728, 67477258299421080, 67485200477170084⟩ ⟨4227920, 67610291265089760, 67618236908766595⟩ :=
  span_trace (rows := [(4221415,41553),(4223103,40497),(4224792,40498),(4226481,39795),(4227920,29583)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt306) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4227920 : Span ⟨4227920, 67610291265089760, 67618236908766595⟩ ⟨4236112, 67740166252206360, 67748115361806470⟩ :=
  span_trace (rows := [(4229611,38036),(4231302,37332),(4232994,37333),(4234687,43674),(4236112,30995)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt306) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4236112 : Span ⟨4236112, 67740166252206360, 67748115361806470⟩ ⟨4244304, 67868349960203760, 67876302535724705⟩ :=
  span_trace (rows := [(4237806,34166),(4239501,36633),(4241196,42270),(4242892,38748),(4244304,33113)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt307) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4244304 : Span ⟨4244304, 67868349960203760, 67876302535724705⟩ ⟨4252496, 68001433525616580, 68009389567065429⟩ :=
  span_trace (rows := [(4246001,37693),(4247699,37694),(4249398,38400),(4251097,44390),(4252496,33822)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt307) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4252496 : Span ⟨4252496, 68001433525616580, 68009389567065429⟩ ⟨4260688, 68132091769046580, 68140051276419834⟩ :=
  span_trace (rows := [(4254196,41926),(4255897,36642),(4257599,39462),(4259302,37701),(4260688,32769)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt307) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4260688 : Span ⟨4260688, 68132091769046580, 68140051276419834⟩ ⟨4268880, 68260811279814120, 68268774253108982⟩ :=
  span_trace (rows := [(4262392,40169),(4264096,39113),(4265801,40876),(4267507,34182),(4268880,31363)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt308) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4268880 : Span ⟨4268880, 68260811279814120, 68268774253108982⟩ ⟨4277072, 68390769444592320, 68398735883810577⟩ :=
  span_trace (rows := [(4270587,38060),(4272295,41233),(4274003,39824),(4275712,40530),(4277072,27843)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt308) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span042 : Span ⟨4178768, 66817963734545100, 66825888582663418⟩ ⟨4277072, 68390769444592320, 68398735883810577⟩ :=
  (span_trans (span_trans (span_trans cert4178768 (span_trans cert4186960 cert4195152)) (span_trans cert4203344 (span_trans cert4211536 cert4219728))) (span_trans (span_trans cert4227920 (span_trans cert4236112 cert4244304)) (span_trans cert4252496 (span_trans cert4260688 cert4268880))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4277072 : Span ⟨4277072, 68390769444592320, 68398735883810577⟩ ⟨4285264, 68518544888900700, 68526514794039203⟩ :=
  span_trace (rows := [(4278782,39122),(4280493,41238),(4282205,39829),(4283917,35953),(4285264,28199)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt308) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4285264 : Span ⟨4285264, 68518544888900700, 68526514794039203⟩ ⟨4293456, 68647802281879920, 68655775652940807⟩ :=
  span_trace (rows := [(4286978,38774),(4288692,38423),(4290407,38424),(4292123,38778),(4293456,32080)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt308) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4293456 : Span ⟨4293456, 68647802281879920, 68655775652940807⟩ ⟨4301648, 68778787690778880, 68786764527764644⟩ :=
  span_trace (rows := [(4295173,38427),(4296891,38075),(4298609,39487),(4300328,41956),(4301648,31027)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4301648 : Span ⟨4301648, 68778787690778880, 68786764527764644⟩ ⟨4309840, 68910521698632240, 68918502001543961⟩ :=
  span_trace (rows := [(4303368,41605),(4305089,40196),(4306811,35260),(4308533,42313),(4309840,30678)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4309840 : Span ⟨4309840, 68910521698632240, 68918502001543961⟩ ⟨4318032, 69041782980108840, 69049766748945836⟩ :=
  span_trace (rows := [(4311563,38436),(4313287,40906),(4315012,37028),(4316738,39850),(4318032,33150)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4318032 : Span ⟨4318032, 69041782980108840, 69049766748945836⟩ ⟨4326224, 69168904786626480, 69176892021382779⟩ :=
  span_trace (rows := [(4319759,41968),(4321486,37737),(4323214,32800),(4324943,39502),(4326224,31391)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt310) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4326224 : Span ⟨4326224, 69168904786626480, 69176892021382779⟩ ⟨4334416, 69301176676691520, 69309167377374552⟩ :=
  span_trace (rows := [(4327954,43737),(4329685,41269),(4331416,37037),(4333148,43387),(4334416,25398)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt310) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4334416 : Span ⟨4334416, 69301176676691520, 69309167377374552⟩ ⟨4342608, 69433465202288880, 69441459368898669⟩ :=
  span_trace (rows := [(4336149,37040),(4337883,45507),(4339618,39864),(4341353,40923),(4342608,27518)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt310) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4342608 : Span ⟨4342608, 69433465202288880, 69441459368898669⟩ ⟨4350800, 69560388768713040, 69568386401241846⟩ :=
  span_trace (rows := [(4344345,38808),(4346082,37751),(4347820,38457),(4349559,40575),(4350800,27521)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt310) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4350800 : Span ⟨4350800, 69560388768713040, 69568386401241846⟩ ⟨4358992, 69689774393920560, 69697775492371935⟩ :=
  span_trace (rows := [(4352540,38107),(4354281,43754),(4356022,38109),(4357764,39522),(4358992,27172)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt311) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4358992 : Span ⟨4358992, 69689774393920560, 69697775492371935⟩ ⟨4367184, 69819666016569480, 69827670580944154⟩ :=
  span_trace (rows := [(4360735,38465),(4362479,39172),(4364223,42702),(4365968,37762),(4367184,29293)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt311) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4367184 : Span ⟨4367184, 69819666016569480, 69827670580944154⟩ ⟨4375376, 69953977145638080, 69961985175942429⟩ :=
  span_trace (rows := [(4368930,40940),(4370677,37412),(4372425,44472),(4374173,45885),(4375376,25061)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt311) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span043 : Span ⟨4277072, 68390769444592320, 68398735883810577⟩ ⟨4375376, 69953977145638080, 69961985175942429⟩ :=
  (span_trans (span_trans (span_trans cert4277072 (span_trans cert4285264 cert4293456)) (span_trans cert4301648 (span_trans cert4309840 cert4318032))) (span_trans (span_trans cert4326224 (span_trans cert4334416 cert4342608)) (span_trans cert4350800 (span_trans cert4358992 cert4367184))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4375376 : Span ⟨4375376, 69953977145638080, 69961985175942429⟩ ⟨4383568, 70085367352490160, 70093378848719970⟩ :=
  span_trace (rows := [(4377126,39886),(4378876,36004),(4380627,44830),(4382379,40595),(4383568,28241)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt312) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4383568 : Span ⟨4383568, 70085367352490160, 70093378848719970⟩ ⟨4391760, 70214326692181980, 70222341654333744⟩ :=
  span_trace (rows := [(4385321,42362),(4387075,38480),(4388829,38128),(4390584,41306),(4391760,25773)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt312) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4391760 : Span ⟨4391760, 70214326692181980, 70222341654333744⟩ ⟨4399952, 70342567238248140, 70350585666320821⟩ :=
  span_trace (rows := [(4393516,41661),(4395273,36719),(4397031,42370),(4398789,37427),(4399952,26835)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt312) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4399952 : Span ⟨4399952, 70342567238248140, 70350585666320821⟩ ⟨4408144, 70471557769563060, 70479579663557740⟩ :=
  span_trace (rows := [(4401711,38135),(4403471,43433),(4405232,42022),(4406994,38491),(4408144,24013)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt312) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4408144 : Span ⟨4408144, 70471557769563060, 70479579663557740⟩ ⟨4416336, 70605460634942640, 70613485994866406⟩ :=
  span_trace (rows := [(4409907,39199),(4411670,43792),(4413434,42380),(4415199,40262),(4416336,27548)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt313) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4416336 : Span ⟨4416336, 70605460634942640, 70613485994866406⟩ ⟨4424528, 70741828331694300, 70749857157550708⟩ :=
  span_trace (rows := [(4418102,40970),(4419869,43444),(4421636,40619),(4423404,45212),(4424528,26492)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt313) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4424528 : Span ⟨4424528, 70741828331694300, 70749857157550708⟩ ⟨4432720, 70874784358026000, 70882816649810128⟩ :=
  span_trace (rows := [(4426297,42035),(4428067,42036),(4429838,44510),(4431609,37799),(4432720,25435)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt313) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4432720 : Span ⟨4432720, 70874784358026000, 70882816649810128⟩ ⟨4440912, 71009960534775240, 71017996292490291⟩ :=
  span_trace (rows := [(4434493,41333),(4436266,39921),(4438040,43809),(4439815,41690),(4440912,28265)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt314) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4440912 : Span ⟨4440912, 71009960534775240, 71017996292490291⟩ ⟨4449104, 71141969028911880, 71150008252553284⟩ :=
  span_trace (rows := [(4442688,44872),(4444465,39573),(4446242,42047),(4448020,41342),(4449104,22614)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt314) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4449104 : Span ⟨4449104, 71141969028911880, 71150008252553284⟩ ⟨4457296, 71275218256500720, 71283260946070267⟩ :=
  span_trace (rows := [(4450883,44877),(4452663,39931),(4454444,43466),(4456225,39580),(4457296,24384)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt314) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4457296 : Span ⟨4457296, 71275218256500720, 71283260946070267⟩ ⟨4465488, 71407257942260460, 71415304097756405⟩ :=
  span_trace (rows := [(4459078,42762),(4460861,41349),(4462645,42057),(4464430,38524),(4465488,25801)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt315) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4465488 : Span ⟨4465488, 71407257942260460, 71415304097756405⟩ ⟨4473680, 71537844098383740, 71545893719803986⟩ :=
  span_trace (rows := [(4467274,42414),(4469060,41001),(4470847,40648),(4472635,40650),(4473680,23683)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt315) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span044 : Span ⟨4375376, 69953977145638080, 69961985175942429⟩ ⟨4473680, 71537844098383740, 71545893719803986⟩ :=
  (span_trans (span_trans (span_trans cert4375376 (span_trans cert4383568 cert4391760)) (span_trans cert4399952 (span_trans cert4408144 cert4416336))) (span_trans (span_trans cert4424528 (span_trans cert4432720 cert4440912)) (span_trans cert4449104 (span_trans cert4457296 cert4465488))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4473680 : Span ⟨4473680, 71537844098383740, 71545893719803986⟩ ⟨4481872, 71671141153128000, 71679194240476458⟩ :=
  span_trace (rows := [(4475469,42772),(4477259,40652),(4479049,44542),(4480840,38887),(4481872,25454)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt315) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4481872 : Span ⟨4481872, 71671141153128000, 71679194240476458⟩ ⟨4490064, 71807394480594960, 71815451033875895⟩ :=
  span_trace (rows := [(4483664,39949),(4485457,45253),(4487251,45608),(4489045,43488),(4490064,22274)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt312) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4490064 : Span ⟨4490064, 71807394480594960, 71815451033875895⟩ ⟨4498256, 71936066164207080, 71944126183409554⟩ :=
  span_trace (rows := [(4491860,39954),(4493656,39955),(4495453,42077),(4497251,42432),(4498256,21216)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt312) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4498256 : Span ⟨4498256, 71936066164207080, 71944126183409554⟩ ⟨4506448, 72068920991050500, 72076984476180548⟩ :=
  span_trace (rows := [(4500055,40666),(4501855,40667),(4503655,43497),(4505456,43498),(4506448,23341)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt312) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4506448 : Span ⟨4506448, 72068920991050500, 72076984476180548⟩ ⟨4514640, 72194436775552080, 72202503726599114⟩ :=
  span_trace (rows := [(4508250,41378),(4510053,37489),(4511857,40319),(4513661,38552),(4514640,23343)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt313) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4514640 : Span ⟨4514640, 72194436775552080, 72202503726599114⟩ ⟨4522832, 72323400274126980, 72331470691095974⟩ :=
  span_trace (rows := [(4516445,42090),(4518251,40323),(4520058,41385),(4521866,42094),(4522832,20163)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt313) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4522832 : Span ⟨4522832, 72323400274126980, 72331470691095974⟩ ⟨4531024, 72454094561210340, 72462168444103791⟩ :=
  span_trace (rows := [(4524641,38204),(4526450,42450),(4528260,43512),(4530071,42098),(4531024,22288)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt313) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4531024 : Span ⟨4531024, 72454094561210340, 72462168444103791⟩ ⟨4539216, 72579654707131440, 72587732055941941⟩ :=
  span_trace (rows := [(4532836,39624),(4534649,41040),(4536462,39272),(4538276,40688),(4539216,20521)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt314) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4539216 : Span ⟨4539216, 72579654707131440, 72587732055941941⟩ ⟨4547408, 72714304785171060, 72722385599911725⟩ :=
  span_trace (rows := [(4541031,43520),(4542847,41399),(4544664,42815),(4546481,43524),(4547408,23001)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt314) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4547408 : Span ⟨4547408, 72714304785171060, 72722385599911725⟩ ⟨4555600, 72847253186883780, 72855337467552154⟩ :=
  span_trace (rows := [(4549226,36802),(4551045,41403),(4552865,43174),(4554686,47068),(4555600,23357)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt314) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4555600 : Span ⟨4555600, 72847253186883780, 72855337467552154⟩ ⟨4563792, 72977765176258800, 72985852922851368⟩ :=
  span_trace (rows := [(4557422,39638),(4559244,38223),(4561067,39640),(4562891,45304),(4563792,25484)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt314) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4563792 : Span ⟨4563792, 72977765176258800, 72985852922851368⟩ ⟨4571984, 73107064158068820, 73115155370583832⟩ :=
  span_trace (rows := [(4565617,41058),(4567443,43891),(4569269,44954),(4571096,40353),(4571984,16283)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt315) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span045 : Span ⟨4473680, 71537844098383740, 71545893719803986⟩ ⟨4571984, 73107064158068820, 73115155370583832⟩ :=
  (span_trans (span_trans (span_trans cert4473680 (span_trans cert4481872 cert4490064)) (span_trans cert4498256 (span_trans cert4506448 cert4514640))) (span_trans (span_trans cert4522832 (span_trans cert4531024 cert4539216)) (span_trans cert4547408 (span_trans cert4555600 cert4563792))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4571984 : Span ⟨4571984, 73107064158068820, 73115155370583832⟩ ⟨4580176, 73240059000642600, 73248153679085388⟩ :=
  span_trace (rows := [(4573812,40355),(4575641,43188),(4577471,43543),(4579301,43544),(4580176,21241)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt315) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4580176 : Span ⟨4580176, 73240059000642600, 73248153679085388⟩ ⟨4588368, 73369388480928540, 73377486625293816⟩ :=
  span_trace (rows := [(4582008,40360),(4583840,43547),(4585673,42840),(4587507,42841),(4588368,16995)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt315) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4588368 : Span ⟨4588368, 73369388480928540, 73377486625293816⟩ ⟨4596560, 73504378201086360, 73512479811382290⟩ :=
  span_trace (rows := [(4590203,41072),(4592039,46739),(4593875,42491),(4595712,41784),(4596560,22663)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt316) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4596560 : Span ⟨4596560, 73504378201086360, 73512479811382290⟩ ⟨4604752, 73631529119785560, 73639634196000835⟩ :=
  span_trace (rows := [(4598398,41786),(4600237,38954),(4602077,39309),(4603917,45684),(4604752,17707)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt316) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4604752 : Span ⟨4604752, 73631529119785560, 73639634196000835⟩ ⟨4612944, 73767776902075080, 73775885444222824⟩ :=
  span_trace (rows := [(4606593,41790),(4608435,45333),(4610278,43563),(4612122,44273),(4612944,21605)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt316) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4612944 : Span ⟨4612944, 73767776902075080, 73775885444222824⟩ ⟨4621136, 73897412060267400, 73905524068338073⟩ :=
  span_trace (rows := [(4614789,39316),(4616634,38963),(4618480,44985),(4620327,44632),(4621136,19128)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt316) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4621136 : Span ⟨4621136, 73897412060267400, 73905524068338073⟩ ⟨4629328, 74024606647238940, 74032722121229021⟩ :=
  span_trace (rows := [(4622984,39675),(4624833,46052),(4626682,43219),(4628532,37552),(4629328,17005)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt317) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4629328 : Span ⟨4629328, 74024606647238940, 74032722121229021⟩ ⟨4637520, 74157709620772800, 74165828560690813⟩ :=
  span_trace (rows := [(4631179,46765),(4633031,39680),(4634884,42870),(4636737,44288),(4637520,18424)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt317) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4637520 : Span ⟨4637520, 74157709620772800, 74165828560690813⟩ ⟨4645712, 74284933319925900, 74293055725763363⟩ :=
  span_trace (rows := [(4639375,41101),(4641230,46771),(4643086,37914),(4644943,40396),(4645712,17363)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt317) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4645712 : Span ⟨4645712, 74284933319925900, 74293055725763363⟩ ⟨4653904, 74415610278329760, 74423736150091655⟩ :=
  span_trace (rows := [(4647570,49256),(4649429,41107),(4651288,41817),(4653148,39691),(4653904,16656)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt318) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4653904 : Span ⟨4653904, 74415610278329760, 74423736150091655⟩ ⟨4662096, 74542617715562700, 74550747053243733⟩ :=
  span_trace (rows := [(4655765,41465),(4657627,40403),(4659490,40758),(4661353,46076),(4662096,14531)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt318) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4662096 : Span ⟨4662096, 74542617715562700, 74550747053243733⟩ ⟨4670288, 74675781686048400, 74683914489657453⟩ :=
  span_trace (rows := [(4663960,45014),(4665825,41116),(4667691,44307),(4669558,48208),(4670288,13470)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt318) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span046 : Span ⟨4571984, 73107064158068820, 73115155370583832⟩ ⟨4670288, 74675781686048400, 74683914489657453⟩ :=
  (span_trans (span_trans (span_trans cert4571984 (span_trans cert4580176 cert4588368)) (span_trans cert4596560 (span_trans cert4604752 cert4612944))) (span_trans (span_trans cert4621136 (span_trans cert4629328 cert4637520)) (span_trans cert4645712 (span_trans cert4653904 cert4662096))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4670288 : Span ⟨4670288, 74675781686048400, 74683914489657453⟩ ⟨4678480, 74807978023070820, 74816114292606497⟩ :=
  span_trace (rows := [(4672156,45374),(4674024,42184),(4675893,46440),(4677763,41832),(4678480,14889)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt318) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4678480 : Span ⟨4678480, 74807978023070820, 74816114292606497⟩ ⟨4686672, 74946825107285340, 74954964842757236⟩ :=
  span_trace (rows := [(4680351,45733),(4682223,47153),(4684095,45736),(4685968,44319),(4686672,17373)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt319) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4686672 : Span ⟨4686672, 74946825107285340, 74954964842757236⟩ ⟨4694864, 75073890768881400, 75082033970272518⟩ :=
  span_trace (rows := [(4688546,45384),(4690421,38294),(4692297,41486),(4694173,43615),(4694864,14538)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt319) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4694864 : Span ⟨4694864, 75073890768881400, 75082033970272518⟩ ⟨4703056, 75208098619020180, 75216245286340824⟩ :=
  span_trace (rows := [(4696741,48581),(4698619,46809),(4700498,39363),(4702378,44683),(4703056,14185)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt319) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4703056 : Span ⟨4703056, 75208098619020180, 75216245286340824⟩ ⟨4711248, 75337159851347460, 75345309984590205⟩ :=
  span_trace (rows := [(4704937,47168),(4706818,37948),(4708700,42914),(4710583,43625),(4711248,14541)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt320) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4711248 : Span ⟨4711248, 75337159851347460, 75345309984590205⟩ ⟨4719440, 75470169943159200, 75478323542329743⟩ :=
  span_trace (rows := [(4713132,42917),(4715017,42918),(4716903,44338),(4718789,46822),(4719440,14898)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt320) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4719440 : Span ⟨4719440, 75470169943159200, 75478323542329743⟩ ⟨4727632, 75599997796267560, 75608154861361310⟩ :=
  span_trace (rows := [(4721327,42567),(4723215,44696),(4725104,39731),(4726994,44699),(4727632,15609)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt320) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4727632 : Span ⟨4727632, 75599997796267560, 75608154861361310⟩ ⟨4735824, 75735004151957700, 75743164682982128⟩ :=
  span_trace (rows := [(4729523,40443),(4731414,47894),(4733306,45767),(4735199,47187),(4735824,13482)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt320) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4735824 : Span ⟨4735824, 75735004151957700, 75743164682982128⟩ ⟨4744016, 75865599318994320, 75873763315943062⟩ :=
  span_trace (rows := [(4737718,45415),(4739613,42223),(4741508,40095),(4743404,47547),(4744016,13129)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt321) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4744016 : Span ⟨4744016, 75865599318994320, 75873763315943062⟩ ⟨4752208, 75992519419682580, 76000686882550334⟩ :=
  span_trace (rows := [(4745913,41517),(4747811,42582),(4749710,43648),(4751609,41875),(4752208,13485)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt321) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4752208 : Span ⟨4752208, 75992519419682580, 76000686882550334⟩ ⟨4760400, 76124126581602000, 76132297510395528⟩ :=
  span_trace (rows := [(4754108,41166),(4756009,45071),(4757911,42588),(4759814,46138),(4760400,14906)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt321) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4760400 : Span ⟨4760400, 76124126581602000, 76132297510395528⟩ ⟨4768592, 76255011484159860, 76263185878878120⟩ :=
  span_trace (rows := [(4762304,42591),(4764208,40107),(4766113,49692),(4768019,41529),(4768592,14908)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt321) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span047 : Span ⟨4670288, 74675781686048400, 74683914489657453⟩ ⟨4768592, 76255011484159860, 76263185878878120⟩ :=
  (span_trans (span_trans (span_trans cert4670288 (span_trans cert4678480 cert4686672)) (span_trans cert4694864 (span_trans cert4703056 cert4711248))) (span_trans (span_trans cert4719440 (span_trans cert4727632 cert4735824)) (span_trans cert4744016 (span_trans cert4752208 cert4760400))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4768592 : Span ⟨4768592, 76255011484159860, 76263185878878120⟩ ⟨4776784, 76382958828968880, 76391136689607634⟩ :=
  span_trace (rows := [(4770499,44725),(4772407,38692),(4774315,39403),(4776224,50764),(4776784,11005)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt322) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4776784 : Span ⟨4776784, 76382958828968880, 76391136689607634⟩ ⟨4784976, 76512642507463800, 76520823834025553⟩ :=
  span_trace (rows := [(4778694,42955),(4780605,42246),(4782517,47573),(4784430,42249),(4784976,12071)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt322) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4784976 : Span ⟨4784976, 76512642507463800, 76520823834025553⟩ ⟨4793168, 76640617578160020, 76648802370642307⟩ :=
  span_trace (rows := [(4786889,43670),(4788803,45092),(4790718,42607),(4792634,40478),(4793168,12782)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt322) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4793168 : Span ⟨4793168, 76640617578160020, 76648802370642307⟩ ⟨4801360, 76772791734472680, 76780979992881559⟩ :=
  span_trace (rows := [(4795085,42965),(4797003,46162),(4798921,44387),(4800840,44034),(4801360,13139)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4801360 : Span ⟨4801360, 76772791734472680, 76780979992881559⟩ ⟨4809552, 76905964022724540, 76914155747061451⟩ :=
  span_trace (rows := [(4803280,46166),(4805201,47587),(4807123,46523),(4809045,41552),(4809552,10299)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4809552 : Span ⟨4809552, 76905964022724540, 76914155747061451⟩ ⟨4817744, 77036443434182100, 77044638624443158⟩ :=
  span_trace (rows := [(4811475,42974),(4813399,42975),(4815324,43332),(4817250,46530),(4817744,12431)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4817744 : Span ⟨4817744, 77036443434182100, 77044638624443158⟩ ⟨4825936, 77165706372338760, 77173905028522210⟩ :=
  span_trace (rows := [(4819671,45466),(4821598,42270),(4823526,47954),(4825455,41917),(4825936,8880)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4825936 : Span ⟨4825936, 77165706372338760, 77173905028522210⟩ ⟨4834128, 77293998904443420, 77302201026547862⟩ :=
  span_trace (rows := [(4827866,42984),(4829797,45472),(4831728,39078),(4833660,47250),(4834128,10303)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt324) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4834128 : Span ⟨4834128, 77293998904443420, 77302201026547862⟩ ⟨4842320, 77431170651923880, 77439376239962124⟩ :=
  span_trace (rows := [(4836061,51871),(4837995,49740),(4839930,43701),(4841865,42992),(4842320,9593)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt324) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4842320 : Span ⟨4842320, 77431170651923880, 77439376239962124⟩ ⟨4850512, 77561214766952400, 77569423820914163⟩ :=
  span_trace (rows := [(4844256,41927),(4846193,44771),(4848131,45128),(4850070,44773),(4850512,11015)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt324) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4850512 : Span ⟨4850512, 77561214766952400, 77569423820914163⟩ ⟨4858704, 77690287782781740, 77698500302665621⟩ :=
  span_trace (rows := [(4852452,47262),(4854392,42999),(4856333,43356),(4858275,41935),(4858704,10661)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt324) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4858704 : Span ⟨4858704, 77690287782781740, 77698500302665621⟩ ⟨4866896, 77824548312106200, 77832764297919683⟩ :=
  span_trace (rows := [(4860647,48689),(4862591,42293),(4864536,45848),(4866481,45494),(4866896,11373)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt325) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span048 : Span ⟨4768592, 76255011484159860, 76263185878878120⟩ ⟨4866896, 77824548312106200, 77832764297919683⟩ :=
  (span_trans (span_trans (span_trans cert4768592 (span_trans cert4776784 cert4784976)) (span_trans cert4793168 (span_trans cert4801360 cert4809552))) (span_trans (span_trans cert4817744 (span_trans cert4825936 cert4834128)) (span_trans cert4842320 (span_trans cert4850512 cert4858704))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4866896 : Span ⟨4866896, 77824548312106200, 77832764297919683⟩ ⟨4875088, 77954634709112700, 77962854160849763⟩ :=
  span_trace (rows := [(4868842,48694),(4870789,41942),(4872737,49052),(4874686,40878),(4875088,7109)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt325) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4875088 : Span ⟨4875088, 77954634709112700, 77962854160849763⟩ ⟨4883280, 78087200493582060, 78095423411246280⟩ :=
  span_trace (rows := [(4877038,44790),(4878988,43724),(4880939,45147),(4882891,49415),(4883280,8176)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt325) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4883280 : Span ⟨4883280, 78087200493582060, 78095423411246280⟩ ⟨4891472, 78223970215698120, 78232196599295562⟩ :=
  span_trace (rows := [(4885233,44794),(4887187,46929),(4889141,46219),(4891096,51553),(4891472,7822)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt322) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4891472 : Span ⟨4891472, 78223970215698120, 78232196599295562⟩ ⟨4899664, 78359522078218920, 78367751927747827⟩ :=
  span_trace (rows := [(4893428,45155),(4895385,46934),(4897343,46579),(4899301,47647),(4899664,9245)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt322) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4899664 : Span ⟨4899664, 78359522078218920, 78367751927747827⟩ ⟨4907856, 78491391249772380, 78499624565227439⟩ :=
  span_trace (rows := [(4901623,50849),(4903583,41605),(4905544,42673),(4907506,46941),(4907856,8179)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4907856 : Span ⟨4907856, 78491391249772380, 78499624565227439⟩ ⟨4916048, 78619330276815240, 78627567058190781⟩ :=
  span_trace (rows := [(4909819,45520),(4911782,43743),(4913746,43033),(4915711,46235),(4916048,6046)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4916048 : Span ⟨4916048, 78619330276815240, 78627567058190781⟩ ⟨4924240, 78750735039758100, 78758975287059123⟩ :=
  span_trace (rows := [(4918014,41613),(4919981,47305),(4921948,49084),(4923916,45529),(4924240,6046)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4924240 : Span ⟨4924240, 78750735039758100, 78758975287059123⟩ ⟨4932432, 78882400426040640, 78890644139267521⟩ :=
  span_trace (rows := [(4926209,45530),(4928179,45531),(4930150,45177),(4932122,46245),(4932432,7470)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4932432 : Span ⟨4932432, 78882400426040640, 78890644139267521⟩ ⟨4940624, 79013586847621800, 79021834026773848⟩ :=
  span_trace (rows := [(4934404,45179),(4936377,45892),(4938351,46249),(4940326,44471),(4940624,7471)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt324) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4940624 : Span ⟨4940624, 79013586847621800, 79021834026773848⟩ ⟨4948816, 79144293611354400, 79152544256430923⟩ :=
  span_trace (rows := [(4942600,41982),(4944577,50522),(4946554,48033),(4948532,41985),(4948816,6048)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt324) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4948816 : Span ⟨4948816, 79144293611354400, 79152544256430923⟩ ⟨4957008, 79277975362783560, 79286229473788850⟩ :=
  span_trace (rows := [(4950795,47680),(4952775,45902),(4954756,45903),(4956737,47328),(4957008,6049)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt324) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4957008 : Span ⟨4957008, 79277975362783560, 79286229473788850⟩ ⟨4965200, 79411670977156320, 79419928554090397⟩ :=
  span_trace (rows := [(4958990,44482),(4960973,44483),(4962957,49467),(4964942,47333),(4965200,7117)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt325) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span049 : Span ⟨4866896, 77824548312106200, 77832764297919683⟩ ⟨4965200, 79411670977156320, 79419928554090397⟩ :=
  (span_trans (span_trans (span_trans cert4866896 (span_trans cert4875088 cert4883280)) (span_trans cert4891472 (span_trans cert4899664 cert4907856))) (span_trans (span_trans cert4916048 (span_trans cert4924240 cert4932432)) (span_trans cert4940624 (span_trans cert4948816 cert4957008))))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks


set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4965200 : Span ⟨4965200, 79411670977156320, 79419928554090397⟩ ⟨4973392, 79543653824847300, 79551914867707693⟩ :=
  span_trace (rows := [(4967186,46978),(4969172,48047),(4971159,41998),(4973147,47694),(4973392,5694)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt325) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4973392 : Span ⟨4973392, 79543653824847300, 79551914867707693⟩ ⟨4981584, 79675403775085800, 79683668283872173⟩ :=
  span_trace (rows := [(4975381,42356),(4977371,50188),(4979361,48409),(4981352,43783),(4981584,5339)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt325) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4981584 : Span ⟨4981584, 79675403775085800, 79683668283872173⟩ ⟨4989776, 79810622926960200, 79818890901677558⟩ :=
  span_trace (rows := [(4983576,43784),(4985569,49125),(4987563,49127),(4989558,48772),(4989776,4272)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt325) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4989776 : Span ⟨4989776, 79810622926960200, 79818890901677558⟩ ⟨4997968, 79938451743601440, 79946723184239121⟩ :=
  span_trace (rows := [(4991771,50197),(4993767,44502),(4995764,44503),(4997762,42012),(4997968,3204)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt326) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem cert4997968 : Span ⟨4997968, 79938451743601440, 79946723184239121⟩ ⟨5000000, 79973003051082900, 79981275878064790⟩ :=
  span_trace (rows := [(4999967,49491),(5000000,356)]) wheel2236 (by decide) (by decide) (by decide)
    (weight_at (by decide +kernel) wt326) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem span050 : Span ⟨4965200, 79411670977156320, 79419928554090397⟩ ⟨5000000, 79973003051082900, 79981275878064790⟩ :=
  (span_trans (span_trans cert4965200 cert4973392) (span_trans cert4981584 (span_trans cert4989776 cert4997968)))
end GoldbachPrimeBlocks

namespace GoldbachPrimeBlocks
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem finite_span : Span ⟨50000, 795694839545100, 795728111757733⟩ ⟨5000000, 79973003051082900, 79981275878064790⟩ :=
  (span_trans (span_trans (span_trans (span_trans (span_trans span000 (span_trans span001 span002)) (span_trans span003 (span_trans span004 span005))) (span_trans (span_trans span006 (span_trans span007 span008)) (span_trans span009 (span_trans span010 span011)))) (span_trans (span_trans (span_trans span012 (span_trans span013 span014)) (span_trans span015 (span_trans span016 span017))) (span_trans (span_trans span018 (span_trans span019 span020)) (span_trans (span_trans span021 span022) (span_trans span023 span024))))) (span_trans (span_trans (span_trans (span_trans span025 (span_trans span026 span027)) (span_trans span028 (span_trans span029 span030))) (span_trans (span_trans span031 (span_trans span032 span033)) (span_trans (span_trans span034 span035) (span_trans span036 span037)))) (span_trans (span_trans (span_trans span038 (span_trans span039 span040)) (span_trans span041 (span_trans span042 span043))) (span_trans (span_trans span044 (span_trans span045 span046)) (span_trans (span_trans span047 span048) (span_trans span049 span050))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem checked_finite (n : ℕ) (ha : 50000 < n) (hb : n ≤ 5000000) : target n :=
  (finite_span start50000).2 n ha hb
end GoldbachPrimeBlocks

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1.H1 := fun n hn hb _ => GoldbachPrimeBlocks.checked_finite n hn hb
