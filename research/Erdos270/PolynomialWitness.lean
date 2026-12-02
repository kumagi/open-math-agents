import BinaryWitness

/-! A rational, finite certificate excludes a root of any given rational polynomial. -/
namespace Erdos270Binary
open Filter Finset Polynomial Plateau270 Erdos270Modular
open scoped Polynomial

def partialRat (b : ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, ((P i (order b (i+1)):ℚ))⁻¹

def mass (p : ℚ[X]) : ℚ := ∑ i ∈ range (p.natDegree+1), |p.coeff i| * i

def polyCert (p : ℚ[X]) (b : ℕ → Bool) (n : ℕ) : Prop :=
  mass p / (nextDen (order b) n:ℚ) < |p.eval (partialRat b n)|

private lemma order_ge_two (b : ℕ → Bool) (n : ℕ) : 2 ≤ order b n := by
  unfold order; omega

private lemma nextDen_ge (b : ℕ → Bool) (n : ℕ) : n+2 ≤ nextDen (order b) n := by
  let k := order b (n+1)-2
  have h : order b (n+1)-1=k+1 := by dsimp [k]; have := order_ge_two b (n+1); omega
  unfold nextDen
  rw [h,psucc]
  exact (show n+2 ≤ n+2+k by omega).trans
    ((Nat.le_mul_of_pos_right _ (ppos _ _)).trans (Nat.le_mul_of_pos_left _ (by omega)))

private lemma partial_cast (b : ℕ → Bool) (n : ℕ) :
    (partialRat b n:ℝ)=∑ i ∈ range n, term i (order b (i+1)) := by
  unfold partialRat term
  push_cast
  rfl

private lemma error_bounds (b : ℕ → Bool) (n : ℕ) :
    0 ≤ Erdos270.series (order b)-(partialRat b n:ℝ) ∧
    Erdos270.series (order b)-(partialRat b n:ℝ) ≤ (nextDen (order b) n:ℝ)⁻¹ := by
  obtain ⟨hs,hp,hu⟩ := tail_bounds (order b) (order_monotone b) (order_ge_two b (n+1))
  have he := hs.sum_add_tsum_nat_add n
  rw [← series_eq] at he
  rw [partial_cast]
  constructor <;> linarith

private lemma eval_lipschitz (p : ℚ[X]) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |aeval x p-aeval y p| ≤ (mass p:ℝ)*|x-y| := by
  have hmax := max_le hx hy
  have hterm (i : ℕ) : |x^i-y^i| ≤ |x-y| * i :=
    (abs_pow_sub_pow_le x y i).trans <| mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left (abs_nonneg x)) hmax)
  rw [aeval_eq_sum_range,aeval_eq_sum_range,← sum_sub_distrib]
  unfold mass
  push_cast
  rw [sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [Rat.smul_def,← mul_sub,abs_mul]
  calc
    _ ≤ |(p.coeff i:ℝ)| * (|x-y| * i) := mul_le_mul_of_nonneg_left (hterm i) (abs_nonneg _)
    _ = _ := by ring

private lemma eval_cast (p : ℚ[X]) (x : ℚ) : aeval (x:ℝ) p=((p.eval x:ℚ):ℝ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval x p

theorem excludes_root {p : ℚ[X]} {b : ℕ → Bool} {n : ℕ} (hc : polyCert p b n) :
    aeval (Erdos270.series (order b)) p ≠ 0 := by
  let x := Erdos270.series (order b)
  let s : ℝ := partialRat b n
  obtain ⟨hl,hu⟩ := error_bounds b n
  change 0 ≤ x-s at hl
  change x-s ≤ _ at hu
  have hs : 0 ≤ s := by dsimp [s]; rw [partial_cast]; apply sum_nonneg; intro i hi; unfold term; positivity
  have hx : x ≤ 1 := by
    have h0 := (error_bounds b 0).2
    simp only [partialRat,range_zero,sum_empty,Rat.cast_zero,sub_zero] at h0
    have h1 : (1:ℝ) ≤ nextDen (order b) 0 := by exact_mod_cast (Nat.le_trans (by decide : 1≤0+2) (nextDen_ge b 0))
    exact h0.trans (inv_le_one_of_one_le₀ h1)
  have hm : 0 ≤ mass p := by unfold mass; positivity
  have he := eval_lipschitz p (x:=x) (y:=s)
    (by rw [abs_of_nonneg (by linarith)]; exact hx)
    (by rw [abs_of_nonneg hs]; linarith)
  intro hz
  change aeval x p=0 at hz
  rw [hz,zero_sub,abs_neg,abs_of_nonneg hl,eval_cast] at he
  have hcr : (mass p:ℝ)/(nextDen (order b) n:ℝ) < |((p.eval (partialRat b n):ℚ):ℝ)| := by exact_mod_cast hc
  rw [div_eq_mul_inv] at hcr
  exact (not_lt_of_ge (he.trans (mul_le_mul_of_nonneg_left hu (by exact_mod_cast hm)))) hcr

theorem eventually_polyCert {p : ℚ[X]} {b : ℕ → Bool}
    (hp : aeval (Erdos270.series (order b)) p ≠ 0) :
    ∀ᶠ n in atTop, polyCert p b n := by
  have hs := (tail_bounds (order b) (order_monotone b) (n:=0) (order_ge_two b 1)).1
  have hlim : Tendsto (fun n => (partialRat b n:ℝ)) atTop (nhds (Erdos270.series (order b))) := by
    simp_rw [partial_cast,series_eq]
    exact hs.hasSum.tendsto_sum_nat
  have hpoly := (p.continuous_aeval.abs.continuousAt.tendsto).comp hlim
  have hg : Tendsto (fun n => (nextDen (order b) n:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun n => (by have := nextDen_ge b n; omega : n ≤ nextDen (order b) n)) tendsto_id
  have hsmall : Tendsto (fun n => (mass p:ℝ)/(nextDen (order b) n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hg
  filter_upwards [hsmall.eventually_lt hpoly (abs_pos.mpr hp)] with n hn
  change _ < |aeval (partialRat b n:ℝ) p| at hn
  rw [eval_cast] at hn
  exact_mod_cast hn

theorem polyCert_iff {p : ℚ[X]} {b : ℕ → Bool} :
    (∃ n, polyCert p b n) ↔ aeval (Erdos270.series (order b)) p ≠ 0 :=
  ⟨fun ⟨_,hn⟩ => excludes_root hn, fun hp => (eventually_polyCert hp).exists⟩

theorem polyCert_prefix {p : ℚ[X]} {b c : ℕ → Bool} {k : ℕ}
    (he : ∀ j<k+1, b j=c j) :
    polyCert p b (2*k+1) ↔ polyCert p c (2*k+1) := by
  have ho {j : ℕ} (hj : j≤2*(k+1)) := order_prefix_congr he hj
  have hs : partialRat b (2*k+1)=partialRat c (2*k+1) := by
    unfold partialRat
    apply sum_congr rfl
    intro j hj
    rw [ho (by have := mem_range.mp hj; omega : j+1≤2*(k+1))]
  simp only [polyCert,hs,nextDen,ho (by omega : 2*k+1+1≤2*(k+1))]

/-- Any finite binary word has a strictly longer extension giving a rational
certificate that rules out a root of a chosen nonzero rational polynomial. -/
theorem extend_to_exclude_root (p : ℚ[X]) (hp : p ≠ 0) (a : ℕ → Bool) (N : ℕ) :
    ∃ b : ℕ → Bool, ∃ k ≥ N, (∀ i<N, b i=a i) ∧
      ∀ c : ℕ → Bool, (∀ j<k+1, c j=b j) → polyCert p c (2*k+1) := by
  classical
  have hex : {t : ℕ → Bool | Transcendental ℚ (Erdos270.series (order (extend a N t)))}.Nonempty := by
    by_contra h
    exact uncountable_transcendental_tails a N (by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact Set.countable_empty)
  obtain ⟨t,ht⟩ := hex
  let b := extend a N t
  have hn : aeval (Erdos270.series (order b)) p ≠ 0 := fun h => ht ⟨p,hp,h⟩
  have hg : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => (by omega : k≤2*k+1)) tendsto_id
  obtain ⟨k,hk,hc⟩ := ((eventually_ge_atTop N).and (hg.eventually (eventually_polyCert hn))).exists
  exact ⟨b,k,hk,fun i hi => by simp [b,extend,hi],fun c he => (polyCert_prefix he).mpr hc⟩

#print axioms extend_to_exclude_root
#print axioms eventually_polyCert
#print axioms polyCert_iff
#print axioms excludes_root
end Erdos270Binary
