import OMAReductions.R_oeis_a166251_R2
import Mathlib

-- Reduction oeis-a166251.R2.H1.R1 of step oeis-a166251.R2.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376568
-- Adapted from our translated-window, rational approximation and integration arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379395
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379456
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379565
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379666

/-!
# A Laplace transform from ordinary prime-free windows

Use just the zero-count case of the short-interval law studied by
Gallagher (1976), at positive rational multiples of log x. This is
conjectural. There is no prime condition on the start of the interval.

Approximate real widths, then use a discrete difference in the length
and monotone secants to recover the frequency at prime anchors. Replace
the global logarithm by the logarithm of each prime, reindex exactly,
and integrate the empirical distribution against an exponential density.
This gives the transform at all positive parameters.
-/

namespace OMA.R_oeis_a166251_R2_H1_R1

open Filter Finset
open scoped Topology

/-- Prime number theorem. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1)

/-- Void frequencies at rational widths, over all integer starts. -/
def H2 : Prop :=
  ∀ c : ℚ, 0 < c → Tendsto (fun x : ℕ =>
    let h := ⌊(c:ℝ) * Real.log x⌋₊
    (((range (x+1)).filter fun t =>
      ((Ico t (t+h)).filter Nat.Prime).card = 0).card : ℝ) / x)
    atTop (𝓝 (Real.exp (-(c:ℝ))))

lemma interpolate (h₂ : H2) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ =>
      let h := ⌊c * Real.log x⌋₊
      (((range (x+1)).filter fun t =>
        ((Ico t (t+h)).filter Nat.Prime).card = 0).card : ℝ) / x)
      atTop (𝓝 (Real.exp (-c))) := by
  let M := fun a : ℝ => fun x : ℕ =>
    -((((range (x+1)).filter fun t =>
        ((Ico t (t+⌊a * Real.log x⌋₊)).filter Nat.Prime).card = 0).card : ℝ) / x)
  let F := fun a : ℝ => -Real.exp (-a)
  have hm (x : ℕ) (hx : 1 ≤ x) (a b : ℝ) (hab : a ≤ b) : M a x ≤ M b x := by
    have hl := Real.log_nonneg (by exact_mod_cast hx : 1 ≤ (x:ℝ))
    have he := Nat.floor_mono (mul_le_mul_of_nonneg_right hab hl)
    refine neg_le_neg (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
    intro t ht
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,Nat.eq_zero_of_le_zero ((card_le_card
      (filter_subset_filter _ (Ico_subset_Ico_right (Nat.add_le_add_left he t)))).trans hz.le)⟩
  have hf (a b : ℝ) (hab : a ≤ b) : F a ≤ F b :=
    neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg hab))
  have cont : Tendsto F (𝓝 c) (𝓝 (F c)) := (show Continuous F by unfold F; fun_prop).tendsto c
  suffices h : Tendsto (M c) atTop (𝓝 (F c)) by
    simpa only [M,F,neg_neg] using h.neg
  rw [tendsto_order]
  constructor
  · intro z hz
    have he : ∀ᶠ a in 𝓝[<] c, 0 < a ∧ a < c ∧ z < F a :=
      ((lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin
          ((cont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hz)))
    obtain ⟨a,ha,hab,hz'⟩ := he.exists
    obtain ⟨q,hq,hqc⟩ := exists_rat_btwn hab
    have hp : 0 < q := by exact_mod_cast ha.trans hq
    have h := (h₂ q hp).neg
    filter_upwards [eventually_ge_atTop 1,h.eventually
      (lt_mem_nhds (hz'.trans_le (hf _ _ hq.le)))] with x hx hxx
    exact lt_of_lt_of_le hxx (hm x hx _ _ hqc.le)
  · intro z hz
    have he : ∀ᶠ b in 𝓝[>] c, c < b ∧ F b < z :=
      Eventually.and self_mem_nhdsWithin
        ((cont.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz))
    obtain ⟨b,hb,hz'⟩ := he.exists
    obtain ⟨q,hcq,hq⟩ := exists_rat_btwn hb
    have hp : 0 < q := by exact_mod_cast hc.trans hcq
    have h := (h₂ q hp).neg
    filter_upwards [eventually_ge_atTop 1,h.eventually
      (gt_mem_nhds ((hf _ _ hq.le).trans_lt hz'))] with x hx hxx
    exact lt_of_le_of_lt (hm x hx _ _ hcq.le) hxx

lemma near {c : ℝ} (hc : 0 < c) : ∀ᶠ a in 𝓝 c, 0 < a := lt_mem_nhds hc

lemma window (t h : ℕ) :
    (Ico t (t+(h+1))).filter Nat.Prime =
      if t.Prime then insert t ((Ioc t (t+h)).filter Nat.Prime)
      else (Ioc t (t+h)).filter Nat.Prime := by
  ext p
  split <;> simp only [mem_filter,mem_Ico,mem_insert,mem_Ioc] <;> grind

lemma difference (t h : ℕ) :
    let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
    A t (h+1) - A (t+1) h =
      if t.Prime then (if ((Ioc t (t+h)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0)
      else 0 := by
  intro A
  have e : Ico (t+1) (t+1+h) = Ioc t (t+h) := by
    ext p; simp only [mem_Ico,mem_Ioc]; omega
  unfold A
  rw [e,window]
  split
  · rw [card_insert_of_notMem (by simp),if_neg (Nat.succ_ne_zero _)]
    split <;> norm_num
  · simp

lemma telescope (x h : ℕ) :
    let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
    let B := fun j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
    (∑ j ∈ range h, B j) = (∑ t ∈ range (x+1), A t h) +
      ∑ j ∈ range h, (A 0 j - A (x+1) j) := by
  intro A B
  induction h with
  | zero => simp only [range_zero,sum_empty,add_zero,A,Ico_self,filter_empty,card_empty,if_true,sub_self,sum_const_zero]
  | succ h ih =>
    rw [sum_range_succ,ih,sum_range_succ _ h]
    have he : B h = ∑ t ∈ range (x+1), (A t (h+1) - A (t+1) h) := by
      unfold B
      rw [sum_filter]
      exact sum_congr rfl fun t _ => (difference t h).symm
    rw [sum_sub_distrib] at he
    rw [he]
    have hh := sum_range_sub' (fun t => A t h) (x+1)
    rw [sum_sub_distrib] at hh
    linarith

lemma endpoint (x h : ℕ) :
    let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
    |∑ j ∈ range h, (A 0 j - A (x+1) j)| ≤ (h:ℝ) := by
  intro A
  have hm (t j : ℕ) : -(1:ℝ) ≤ A t j ∧ A t j ≤ 0 := by
    unfold A
    split <;> norm_num
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range h, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [abs_le]
      constructor <;> linarith [hm 0 j,hm (x+1) j]
    _ = _ := by simp

lemma log_power (k : ℕ) (c s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℕ => (c * Real.log x)^k / (x:ℝ)^s) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c^k)
  simpa only [Function.comp_def,Pi.div_apply,Real.rpow_natCast,mul_zero,mul_pow,
    mul_div_assoc] using h

lemma mass (h₂ : H2) (c : ℝ) (hc : 0 < c) :
    let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
    Tendsto (fun x : ℕ => (∑ j ∈ range ⌊c * Real.log x⌋₊, B x j) / x)
      atTop (𝓝 (Real.exp (-c) - 1)) := by
  intro B
  let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
  let H := fun x : ℕ => ⌊c * Real.log x⌋₊
  have he : Tendsto (fun x : ℕ => (∑ j ∈ range (H x), (A 0 j - A (x+1) j)) / x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := log_power 1 c 1 (by norm_num)
    simp only [Real.rpow_one,pow_one] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Function.comp_apply, abs_div, Nat.abs_cast]
    have h0 := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
    exact div_le_div_of_nonneg_right ((endpoint x (H x)).trans
      (Nat.floor_le (mul_nonneg hc.le h0))) (by positivity)
  have hu : Tendsto (fun x : ℕ => ((x:ℝ)+1) / x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [add_div,div_self (by positivity)]
  have hl := ((interpolate h₂ c hc).sub hu).add he
  rw [add_zero] at hl
  refine hl.congr fun x => ?_
  rw [telescope x (H x)]
  simp only [A,H,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one,card_range,
    Nat.cast_add,Nat.cast_one,sub_div,add_div]

lemma width (h₁ : H1) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (⌊c * Real.log x⌋₊ : ℝ) * Nat.primeCounting x / x)
      atTop (𝓝 c) := by
  have h := ((tendsto_nat_floor_mul_div_atTop hc.le).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul h₁
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hh := Real.log_pos hx'
  simp only [Function.comp_apply]
  field_simp

lemma chord (B : ℕ → ℝ) (hm : Monotone B) (a b : ℕ) (hab : a ≤ b)
    (p x : ℝ) (hp : 0 < p) (hx : 0 < x) :
    let D := (∑ j ∈ range b, B j) / x - (∑ j ∈ range a, B j) / x
    let W := (b:ℝ) * p / x - (a:ℝ) * p / x
    B a / p * W ≤ D ∧ D ≤ B b / p * W := by
  intro D W
  have he (z : ℝ) : z / p * W = (∑ _j ∈ Ico a b, z) / x := by
    unfold W
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hab]
    field_simp
  unfold D
  rw [he,he,← sub_div,← sum_Ico_eq_sub _ hab]
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun j hj => hm (mem_Ico.mp hj).1) hx.le
  · exact div_le_div_of_nonneg_right (sum_le_sum fun j hj => hm (mem_Ico.mp hj).2.le) hx.le

lemma differentiate (h₁ : H1) (B : ℕ → ℕ → ℝ) (hm : ∀ x, Monotone (B x))
    (F : ℝ → ℝ) (c d : ℝ) (hc : 0 < c) (hd : HasDerivAt F d c)
    (hF : ∀ a : ℝ, 0 < a → Tendsto (fun x : ℕ =>
      (∑ j ∈ range ⌊a * Real.log x⌋₊, B x j) / x) atTop (𝓝 (F a))) :
    Tendsto (fun x : ℕ => B x ⌊c * Real.log x⌋₊ / Nat.primeCounting x) atTop (𝓝 d) := by
  let H := fun a : ℝ => fun x : ℕ => ⌊a * Real.log x⌋₊
  let W := fun a : ℝ => fun x : ℕ => (H a x : ℝ) * Nat.primeCounting x / x
  let M := fun a : ℝ => fun x : ℕ => (∑ j ∈ range (H a x), B x j) / x
  let R := fun a b : ℝ => fun x : ℕ => (M b x - M a x) / (W b x - W a x)
  have hr (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a < b) : Tendsto (R a b) atTop (𝓝 (slope F a b)) ∧
      ∀ᶠ x : ℕ in atTop, B x (H a x) / Nat.primeCounting x ≤ R a b x ∧
      R a b x ≤ B x (H b x) / Nat.primeCounting x := by
    have hw := (width h₁ b hb).sub (width h₁ a ha)
    constructor
    · rw [slope_def_field]
      exact ((hF b hb).sub (hF a ha)).div hw (sub_pos.mpr hab).ne'
    · filter_upwards [eventually_ge_atTop 2,hw.eventually (lt_mem_nhds (sub_pos.mpr hab))]
        with x hx hpos
      have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
      have hp : 0 < Nat.primeCounting x :=
        lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting hx)
      have hh : H a x ≤ H b x :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le (Real.log_pos hx').le)
      unfold R
      rw [le_div_iff₀ hpos,div_le_iff₀ hpos]
      exact chord _ (hm x) _ _ hh _ _ (by positivity) (by positivity)
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  rw [tendsto_order]
  constructor
  · intro z hz
    have hu : ∀ᶠ a in 𝓝[<] c, 0 < a ∧ a < c ∧ z < slope F c a :=
      ((near hc).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin
          ((hs.mono_left (nhdsLT_le_nhdsNE c)).eventually (lt_mem_nhds hz)))
    obtain ⟨a,ha,hab,hz'⟩ := hu.exists
    rw [slope_comm] at hz'
    obtain ⟨hl,he⟩ := hr a c ha hc hab
    filter_upwards [he,hl.eventually (lt_mem_nhds hz')] with x hx h using h.trans_le hx.2
  · intro z hz
    have hu : ∀ᶠ b in 𝓝[>] c, 0 < b ∧ c < b ∧ slope F c b < z :=
      ((near hc).filter_mono nhdsWithin_le_nhds).and (Eventually.and self_mem_nhdsWithin
        ((hs.mono_left (nhdsGT_le_nhdsNE c)).eventually (gt_mem_nhds hz)))
    obtain ⟨b,hb,hcb,hz'⟩ := hu.exists
    obtain ⟨hl,he⟩ := hr c b hc hb hcb
    filter_upwards [he,hl.eventually (gt_mem_nhds hz')] with x hx h using hx.1.trans_lt h

lemma monotone_window (t : ℕ) : Monotone (fun j : ℕ =>
    if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0) := by
  intro i j hij
  have h := card_le_card
    (filter_subset_filter Nat.Prime (Ioc_subset_Ioc_right (a := t) (Nat.add_le_add_left hij t)))
  dsimp only
  split <;> split <;> norm_num
  omega

lemma fixed (h₁ : H1) (h₂ : H2) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+⌊c * Real.log x⌋₊)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0) /
        Nat.primeCounting x) atTop (𝓝 (-Real.exp (-c))) := by
  let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
    if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
  have hd : HasDerivAt (fun a : ℝ => Real.exp (-a) - 1) (-Real.exp (-c)) c := by
    simpa using ((hasDerivAt_id' c).neg.exp.sub_const 1)
  refine differentiate h₁ B ?_ _ c _ hc hd (mass h₂)
  exact fun _ _ _ h => sum_le_sum fun t _ => monotone_window t h

lemma initial (h₁ : H1) (w : ℝ) (hw : 0 < w) (c : ℝ) (hc' : c < w) :
    Tendsto (fun x : ℕ => (x:ℝ)^(c/w) / Nat.primeCounting x)
      atTop (𝓝 0) := by
  have h := (log_power 1 1 (1-c/w) (sub_pos.mpr ((div_lt_one hw).mpr hc'))).div
    h₁ (by norm_num)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hp : 0 < Nat.primeCounting x :=
    lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting hx)
  simp only [Pi.div_apply]
  rw [Real.rpow_sub (by positivity),Real.rpow_one,pow_one,one_mul]
  field_simp

lemma compare_scales (x : ℕ) (hx : 1 ≤ x) (w : ℝ) (hw : 0 < w) (c : ℝ) :
    let S := (range (x+1)).filter Nat.Prime
    let f := fun (t : ℕ) (u : ℝ) =>
      if ((Ioc t (t+⌊u⌋₊)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
    (∑ t ∈ S, f t (c * Real.log x)) ≤
      (∑ t ∈ S, f t (w * Real.log t)) + (x:ℝ)^(c/w) ∧
    (∑ t ∈ S, f t (w * Real.log t)) ≤ ∑ t ∈ S, f t (w * Real.log x) := by
  intro S f
  have hmono (t : ℕ) : Monotone (f t) := by
    intro u v huv
    exact monotone_window t (Nat.floor_mono huv)
  have hx' : 0 < (x:ℝ) := by positivity
  constructor
  · let y := (x:ℝ)^(c/w)
    have hy : 0 < y := by unfold y; positivity
    calc
      _ ≤ ∑ t ∈ S, (f t (w * Real.log t) + if (t:ℝ) ≤ y then 1 else 0) := by
        apply sum_le_sum
        intro t _
        split
        · unfold f
          split <;> split <;> norm_num
        · rename_i ht
          rw [add_zero]
          apply hmono
          have h := Real.log_le_log hy (le_of_not_ge ht)
          unfold y at h
          rw [Real.log_rpow hx'] at h
          rw [div_mul_eq_mul_div] at h
          exact (div_le_iff₀ hw).mp h |>.trans (le_of_eq (mul_comm _ _))
      _ ≤ _ := by
        rw [sum_add_distrib]
        apply add_le_add_right
        rw [sum_boole]
        have sub : (S.filter fun t : ℕ => (t:ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
          intro t ht
          obtain ⟨ht,hv⟩ := mem_filter.mp ht
          exact mem_Icc.mpr ⟨(mem_filter.mp ht).2.one_le,Nat.le_floor hv⟩
        have hh := card_le_card sub
        simp only [Nat.card_Icc,Nat.add_sub_cancel] at hh
        exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hy.le)
  · refine sum_le_sum fun t ht => hmono t (mul_le_mul_of_nonneg_left ?_ hw.le)
    have h := mem_filter.mp ht
    exact Real.log_le_log (by exact_mod_cast h.2.pos)
      (by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp h.1)))

lemma moving (h₁ : H1) (h₂ : H2) (w : ℝ) (hw : 0 < w) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+⌊w * Real.log t⌋₊)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0) /
        Nat.primeCounting x) atTop (𝓝 (-Real.exp (-w))) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    have hlim : Tendsto (fun c : ℝ => -Real.exp (-c)) (𝓝[<] w)
        (𝓝 (-Real.exp (-w))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact Continuous.tendsto (by fun_prop) w
    have hu : ∀ᶠ c : ℝ in 𝓝[<] w, 0 < c ∧ c < w ∧ z < -Real.exp (-c) :=
      ((near hw).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin (hlim.eventually (lt_mem_nhds hz)))
    obtain ⟨c,hc,hc',hz'⟩ := hu.exists
    have hh := (fixed h₁ h₂ c hc).sub (initial h₁ w hw c hc')
    rw [sub_zero] at hh
    filter_upwards [eventually_ge_atTop 1,hh.eventually (lt_mem_nhds hz')] with x hx h
    apply lt_of_lt_of_le h
    rw [sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (compare_scales x hx w hw c).1 (by positivity)
  · intro z hz
    have hh := fixed h₁ h₂ w hw
    filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds hz)] with x hx h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (compare_scales x hx w hw w).2 (by positivity)) h

lemma reindex (f : ℕ → ℝ) (L : ℝ)
    (hf : Tendsto (fun x : ℕ =>
      (∑ t ∈ range (x+1) with Nat.Prime t, f t) / Nat.primeCounting x) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, f (Nat.nth Nat.Prime k)) / n) atTop (𝓝 L) := by
  let p := Nat.nth Nat.Prime
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime (n : ℕ) : Nat.Prime (p n) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hcount (n : ℕ) : Nat.primeCounting (p n) = n+1 := by
    change Nat.count Nat.Prime (p n + 1) = _
    rw [Nat.count_succ,if_pos (hprime n),Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hsum (n : ℕ) : (∑ t ∈ range (p n+1) with Nat.Prime t, f t) =
      ∑ k ∈ range (n+1), f (p k) := by
    have him : (range (p n+1)).filter Nat.Prime = (range (n+1)).image p := by
      ext t
      simp only [mem_filter,mem_image,mem_range,Nat.lt_succ_iff]
      constructor
      · rintro ⟨ht,htp⟩
        refine ⟨Nat.count Nat.Prime t,hmono.le_iff_le.mp ?_,Nat.nth_count htp⟩
        rwa [show p (Nat.count Nat.Prime t) = t from Nat.nth_count htp]
      · rintro ⟨k,hk,rfl⟩
        exact ⟨hmono.monotone hk,hprime k⟩
    rw [him,sum_image hmono.injective.injOn]
  refine (hf.comp (hmono.tendsto_atTop.comp (tendsto_sub_atTop_nat 1))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,hsum,hcount,Nat.sub_add_cancel hn]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379535
lemma empty_iff (k h : ℕ) :
    let p := Nat.nth Nat.Prime
    ((Ioc (p k) (p k+h)).filter Nat.Prime).card = 0 ↔ p k+h < p (k+1) := by
  intro p
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro he
    by_contra! hle
    exact he (p (k+1)) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm (by omega),hle⟩,
      Nat.prime_nth_prime _⟩)
  · intro hlt q hq
    obtain ⟨ht,hp⟩ := mem_filter.mp hq
    have h : p (Nat.count Nat.Prime q) = q := Nat.nth_count hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp ht
    have hk : k < Nat.count Nat.Prime q := hm.lt_iff_lt.mp (by rwa [h])
    have hq' := hm.monotone (show k+1 ≤ Nat.count Nat.Prime q from hk)
    rw [h] at hq'
    exact (not_le_of_gt hlt) (hq'.trans hb)

lemma gap_iff (k : ℕ) (w : ℝ) (hw : 0 < w) :
    let p := Nat.nth Nat.Prime
    ((Ioc (p k) (p k+⌊w * Real.log (p k)⌋₊)).filter Nat.Prime).card = 0 ↔
      w * Real.log (p k) < (p (k+1) : ℝ) - p k := by
  intro p
  have h := empty_iff k ⌊w * Real.log (p k)⌋₊
  change _ ↔ p k + _ < p (k+1) at h
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl := Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime k).one_le : 1 ≤ ((p k):ℝ))
  rw [h,← Nat.cast_sub (hm (show k < k+1 by omega)).le,← Nat.floor_lt (by positivity)]
  omega

lemma distribution (h₁ : H1) (h₂ : H2) (u : ℝ) (hu : 0 < u) :
    let p := Nat.nth Nat.Prime
    let d := fun i : ℕ => ((p (i+1):ℝ) - p i) / Real.log (p i)
    Tendsto (fun N : ℕ => (∑ i ∈ range N, if d i ≤ u then (1:ℝ) else 0) / N)
      atTop (𝓝 (1 - Real.exp (-u))) := by
  intro p d
  let f := fun t : ℕ => if ((Ioc t (t+⌊u * Real.log t⌋₊)).filter Nat.Prime).card = 0
    then (-1:ℝ) else 0
  have h := (tendsto_const_nhds (x := (1:ℝ))).add (reindex f _ (moving h₁ h₂ u hu))
  rw [← sub_eq_add_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have he : (1:ℝ) = (∑ _i ∈ range N, (1:ℝ)) / N := by
    simp [div_self (by positivity : (N:ℝ) ≠ 0)]
  conv_lhs => lhs; rw [he]
  rw [← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hl := Real.log_pos (show 1 < (p i:ℝ) by exact_mod_cast (Nat.prime_nth_prime i).one_lt)
  have hg := gap_iff i u hu
  change _ ↔ u*Real.log (p i) < (p (i+1):ℝ) - p i at hg
  rw [← lt_div_iff₀ hl] at hg
  change _ ↔ u < d i at hg
  unfold f
  by_cases hi : u < d i
  · rw [if_pos (hg.mpr hi),if_neg (not_le_of_gt hi)]
    norm_num
  · rw [if_neg (mt hg.mp hi),if_pos (le_of_not_gt hi)]
    norm_num

open MeasureTheory

lemma exp_kernel (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    IntegrableOn (fun u : ℝ => if y ≤ u then Real.exp (-t*u) else 0) (Set.Ioi 0) ∧
    t * (∫ u in Set.Ioi (0:ℝ), if y ≤ u then Real.exp (-t*u) else 0) = Real.exp (-t*y) := by
  have he : (fun u : ℝ => if y ≤ u then Real.exp (-t*u) else 0) =
      (Set.Ici y).indicator (fun u => Real.exp (-t*u)) := by
    ext u
    simp [Set.indicator]
  rw [he]
  refine ⟨Integrable.indicator (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0)
    measurableSet_Ici, ?_⟩
  have hs : Set.Ici y ⊆ Set.Ioi (0:ℝ) := fun _ h => lt_of_lt_of_le hy h
  rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_self_of_subset_right hs,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
  field_simp

lemma integrate_limit (t : ℝ) (ht : 0 < t) :
    t * (∫ u in Set.Ioi (0:ℝ), (1-Real.exp (-u)) * Real.exp (-t*u)) = 1/(1+t) := by
  have he : (fun u : ℝ => (1-Real.exp (-u)) * Real.exp (-t*u)) =
      (fun u => Real.exp (-t*u) - Real.exp ((-(1+t))*u)) := by
    ext u
    rw [sub_mul,one_mul,← Real.exp_add]
    congr 2
    ring
  have ht' : -(1+t) < 0 := by linarith
  rw [he,integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0)
      (integrableOn_exp_mul_Ioi ht' 0),integral_exp_mul_Ioi (neg_lt_zero.mpr ht),
      integral_exp_mul_Ioi ht']
  simp only [mul_zero,Real.exp_zero]
  have h1 : 0 < 1+t := by positivity
  field_simp
  ring

lemma kernel_bound (d : ℕ → ℝ) (t u : ℝ) (N : ℕ) :
    ‖(∑ i ∈ range N, if d i ≤ u then Real.exp (-t*u) else 0) / N‖ ≤ Real.exp (-t*u) := by
  have h : (∑ i ∈ range N, if d i ≤ u then Real.exp (-t*u) else 0) ≤
      ∑ _i ∈ range N, Real.exp (-t*u) :=
    sum_le_sum fun i _ => by split <;> simp [(Real.exp_pos _).le]
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
    (sum_nonneg fun _ _ => by split <;> positivity) (by positivity))]
  by_cases hn : N = 0
  · simp [hn,(Real.exp_pos _).le]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N),mul_comm _ (N:ℝ)]
  simpa only [sum_const,card_range,nsmul_eq_mul] using h

lemma laplace (h₁ : H1) (h₂ : H2) (t : ℝ) (ht : 0 < t) :
    let p := Nat.nth Nat.Prime
    let d := fun i : ℕ => ((p (i+1):ℝ) - p i) / Real.log (p i)
    Tendsto (fun N : ℕ => (∑ i ∈ range N, Real.exp (-t * d i)) / N)
      atTop (𝓝 (1/(1+t))) := by
  intro p d
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hd (i : ℕ) : 0 < d i :=
    div_pos (sub_pos.mpr (by exact_mod_cast hp (Nat.lt_succ_self i)))
      (Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime i).one_lt))
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  let F := fun (N : ℕ) (u : ℝ) =>
    (∑ i ∈ range N, if d i ≤ u then Real.exp (-t*u) else 0) / N
  have hi (N : ℕ) : Integrable (F N) μ := by
    exact (integrable_finsetSum (range N) (fun i _ =>
      (exp_kernel t (d i) ht (hd i)).1)).div_const _
  have hf (u : ℝ) (hu : 0 < u) :
      Tendsto (fun N => F N u) atTop (𝓝 ((1-Real.exp (-u)) * Real.exp (-t*u))) := by
    refine ((distribution h₁ h₂ u hu).mul_const (Real.exp (-t*u))).congr fun N => ?_
    simp only [F,d,p,div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul]
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun u => (1-Real.exp (-u)) * Real.exp (-t*u))
    (fun u => Real.exp (-t*u)) (fun N => (hi N).aestronglyMeasurable)
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0)
    (fun N => Eventually.of_forall fun u => kernel_bound d t u N)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hf u hu)
  rw [← integrate_limit t ht]
  refine (h.const_mul t).congr fun N => ?_
  unfold F μ
  rw [integral_div,integral_finsetSum _ (fun i _ => (exp_kernel t (d i) ht (hd i)).1),
    ← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => (exp_kernel t (d i) ht (hd i)).2

theorem main : H1 → H2 → OMA.R_oeis_a166251_R2.H1 := by
  intro h₁ h₂
  dsimp only [OMA.R_oeis_a166251_R2.H1]
  intro t ht _
  exact laplace h₁ h₂ t (by linarith)
end OMA.R_oeis_a166251_R2_H1_R1
