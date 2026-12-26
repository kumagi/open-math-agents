import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R3_H2_R1

/-! # Prime-field density bounds by packing and rescaling -/

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R3.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R3.H2.R1.H2
-- Credit: @kumagi

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/57504
-- Source: https://arxiv.org/abs/2302.05537 (background for the three-term input)
-- Source: https://arxiv.org/abs/2402.17995 (density increment strategy)

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R3_H2_R1_H2_R1

open Filter Real

/-
At level n the desired density is exp(-n²), with log log p at least C n.
We first pack disjoint shorter progressions. The leftover is controlled
one level higher by induction on length. Thus the local increment problem
only needs to treat sets with a perfect packing. The increment is on an
ordinary affine interval, with no modular hypothesis on its length.

H1 counts three-term progressions, using the endpoints and midpoint.
H2 is conjectural. Neither the gain nor the scale loss is claimed to
follow from known inverse theorems.
-/

/-- Kelley–Meka, Theorem 1.2, in natural logarithms on [0,N). -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (u : ℝ), 1 ≤ u →
    ∀ S : Finset ℕ, S ⊆ Finset.range N → N * exp (-u) ≤ (S.card : ℝ) →
      (N : ℝ)^2 * exp (-K * u^12) ≤
        (((S ×ˢ S).filter fun t : ℕ × ℕ => ∃ y ∈ S, t.1 + y = t.2 + t.2).card : ℝ)

/-- Local increment on sets partitioned into disjoint k-term progressions
that contain no (k+1)-term progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ (n p : ℕ), p.Prime →
    B*((n : ℝ)+1) ≤ log (log p) →
    ∀ T : Finset (ZMod p),
      (∃ P : Finset (Finset (ZMod p)), T = P.biUnion id ∧
        (P : Set (Finset (ZMod p))).PairwiseDisjoint id ∧
        ∀ S ∈ P, ∃ a d : ZMod p, d ≠ 0 ∧ S = (Finset.range k).image (fun i : ℕ => a + i*d)) →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k+1 → a + i*d ∈ T) →
      p * exp (-((n : ℝ)+1)^2) < 2 * (T.card : ℝ) →
      ∃ (M : ℕ) (b r : ZMod p), 2 ≤ M ∧ M ≤ p ∧ r ≠ 0 ∧
        log (log p) ≤ log (log M) + B ∧
        4 * (M : ℝ) * exp (-(n : ℝ)^2) <
          (((Finset.range M).filter fun i : ℕ => b + i*r ∈ T).card : ℝ)

-- The interval representatives of an AP-free set contribute only the diagonal.
theorem base_case (base : H1) :
  ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ), p.Prime → C*n ≤ log (log p) →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 3 → a + i*d ∈ E) →
      (E.card : ℝ) ≤ p * exp (-(n : ℝ)^2) := by
  obtain ⟨K,hK,count⟩ := base
  refine ⟨K+25, by positivity, ?_⟩
  intro n p hp scale E free
  let : Fact p.Prime := ⟨hp⟩
  have pp : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have cap : E.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ E
  by_cases hn : n=0
  · simpa [hn] using cap
  have nn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have np : (0 : ℝ) < n := by linarith
  have gap : K * ((n : ℝ)^2)^12 < log p := by
    apply (log_lt_log_iff (by positivity) (log_pos pp)).mp
    rw [log_mul hK.ne' (by positivity), log_pow, log_pow]
    norm_num
    have lk := Real.log_le_sub_one_of_pos hK
    have ln := Real.log_le_sub_one_of_pos np
    nlinarith
  let S := E.image ZMod.val
  have sub : S ⊆ Finset.range p := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  have lift (x : ℕ) (hx : x ∈ S) : (x : ZMod p) ∈ E := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    rwa [ZMod.natCast_zmod_val]
  have card : S.card = E.card := Finset.card_image_of_injective _ (ZMod.val_injective p)
  let pairs := (S ×ˢ S).filter fun t : ℕ × ℕ => ∃ y ∈ S, t.1 + y = t.2 + t.2
  have diag : pairs ⊆ S.image (fun x => (x,x)) := by
    rintro ⟨x,z⟩ h
    obtain ⟨hxz,y,hy,e⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hz⟩ := Finset.mem_product.mp hxz
    change x+y=z+z at e
    have he : (x : ZMod p) + y = z + (z : ZMod p) := by
      rw [← Nat.cast_add, ← Nat.cast_add, e]
    have eq : (z : ZMod p) = x := by
      by_contra neq
      apply free
      refine ⟨x,(z : ZMod p)-x,sub_ne_zero.mpr neq,?_⟩
      intro i hi
      interval_cases i
      · simpa using lift x hx
      · simpa using lift z hz
      · have h₂ : (x : ZMod p) + ↑(2 : ℕ) * ((z : ZMod p)-x) = y := by
          push_cast
          linear_combination -he
        rw [h₂]
        exact lift y hy
    have ev := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp (sub hz)),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (sub hx))] at ev
    exact Finset.mem_image.mpr ⟨x,hx,Prod.ext rfl ev.symm⟩
  by_contra! bad
  have ct := count p ((n : ℝ)^2) (one_le_pow₀ nn) S sub (by rw [card]; exact bad.le)
  have small : pairs.card ≤ p :=
    (Finset.card_le_card diag).trans (Finset.card_image_le.trans (card.le.trans cap))
  have rhs := ct.trans (show (pairs.card : ℝ) ≤ p by exact_mod_cast small)
  have big : 1 < (p : ℝ) * exp (-K * ((n : ℝ)^2)^12) := by
    conv_rhs => lhs; rw [← exp_log (by linarith : (0 : ℝ) < p)]
    rw [← exp_add, one_lt_exp_iff]
    linarith
  have bad' := mul_lt_mul_of_pos_left big (by linarith : (0 : ℝ) < p)
  linarith

theorem packing {k p : ℕ} (hk : 0 < k) (E : Finset (ZMod p)) :
    ∃ P : Finset (Finset (ZMod p)), P.biUnion id ⊆ E ∧
      (P : Set (Finset (ZMod p))).PairwiseDisjoint id ∧
      (∀ S ∈ P, ∃ a d : ZMod p, d ≠ 0 ∧ S = (Finset.range k).image (fun i : ℕ => a + i*d)) ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i*d ∈ E \ P.biUnion id := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i*d ∈ E
    · obtain ⟨a,d,hd,he⟩ := h
      let S := (Finset.range k).image (fun i : ℕ => a + i*d)
      have sub : S ⊆ E := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact he i (Finset.mem_range.mp hi)
      have ha : a ∈ S := by simpa [S] using
        (Finset.mem_image_of_mem (fun i : ℕ => a + i*d) (Finset.mem_range.mpr hk))
      have lt : E \ S ⊂ E :=
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h (sub ha))).2 ha⟩
      obtain ⟨P,hP,dis,tiles,free⟩ := ih _ lt
      refine ⟨insert S P, ?_, ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert]
        exact Finset.union_subset sub (hP.trans Finset.sdiff_subset)
      · rw [Finset.coe_insert]
        apply dis.insert
        intro D hD _
        exact Finset.disjoint_left.mpr fun x hx hy =>
          (Finset.mem_sdiff.mp (hP (Finset.mem_biUnion.mpr ⟨D,hD,hy⟩))).2 hx
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | mem
        · exact ⟨a,d,hd,rfl⟩
        · exact tiles D mem
      · rw [Finset.biUnion_insert]
        have eq : E \ (id S ∪ P.biUnion id) = (E \ S) \ P.biUnion id := by
          ext x
          simp [not_or, and_assoc]
        rw [eq]
        exact free
    · exact ⟨∅, by simp, by simp, by simp, by simpa using h⟩

-- In a window shorter than half the new modulus, equal sums lift
-- exactly. The resulting progression may run in either direction.
theorem window {p q M k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : 2 ≤ k) (short : 2*M < q) (size : M ≤ p)
    (T : Finset (ZMod p)) (b r : ZMod p) (hr : r ≠ 0)
    (free : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i*d ∈ T) :
    ∃ F : Finset (ZMod q),
      F.card = ((Finset.range M).filter fun i : ℕ => b + i*r ∈ T).card ∧
      ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i*d ∈ F := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let S := (Finset.range M).filter fun i : ℕ => b + i*r ∈ T
  have small (i : ℕ) (h : i ∈ S) : i < M := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  refine ⟨S.image (fun i : ℕ => (i : ZMod q)), Finset.card_image_of_injOn ?_, ?_⟩
  · intro i hi j hj eq
    have li := small i hi
    have lj := small j hj
    simpa only [ZMod.val_natCast_of_lt (show i < q by omega),
      ZMod.val_natCast_of_lt (show j < q by omega)] using congrArg ZMod.val eq
  rintro ⟨a,d,hd,h⟩
  let v (i : ℕ) := (a + i*d).val
  have mem (i : ℕ) (hi : i < k) : v i ∈ S := by
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (h i hi)
    have sj := small j hj
    unfold v
    rw [← he, ZMod.val_natCast_of_lt (by omega)]
    exact hj
  have lt (i : ℕ) (hi : i < k) : v i < M := small (v i) (mem i hi)
  have l₀ := lt 0 (by omega)
  have l₁ := lt 1 (by omega)
  have cast (i : ℕ) : (v i : ZMod q) = a + i*d := ZMod.natCast_zmod_val _
  have step (i : ℕ) (hi : i+1 < k) : v (i+1) + v 0 = v i + v 1 := by
    have li := lt i (by omega)
    have ls := lt (i+1) hi
    have e : ((v (i+1) + v 0 : ℕ) : ZMod q) = ((v i + v 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_add, Nat.cast_add, cast, cast, cast, cast]
      push_cast
      ring
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at e
    exact e
  let D : ZMod p := v 1 - (v 0 : ZMod p)
  have ne : D ≠ 0 := by
    intro hD
    have e := congrArg ZMod.val (sub_eq_zero.mp hD)
    rw [ZMod.val_natCast_of_lt (show v 1 < p by omega),
      ZMod.val_natCast_of_lt (show v 0 < p by omega)] at e
    have hq' := congrArg (fun i : ℕ => (i : ZMod q)) e
    simp only [cast, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at hq'
    exact hd (add_left_cancel (hq'.trans (add_zero a).symm))
  have form (i : ℕ) (hi : i < k) : (v i : ZMod p) = v 0 + i*D := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : (v (i+1) : ZMod p) + v 0 = v i + (v 1 : ZMod p) := by
        rw [← Nat.cast_add, ← Nat.cast_add, step i hi]
      rw [ih (by omega)] at e
      rw [Nat.cast_succ]
      unfold D at *
      linear_combination e
  apply free
  refine ⟨b + v 0*r, D*r, mul_ne_zero ne hr, fun i hi => ?_⟩
  have ht := (Finset.mem_filter.mp (mem i hi)).2
  rw [form i hi] at ht
  convert ht using 1
  ring

theorem half_loss (n : ℕ) :
    2 * exp (-((n : ℝ)+2)^2) ≤ exp (-((n : ℝ)+1)^2) := by
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ exp 1 * exp (-((n : ℝ)+2)^2) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem discrete (base : H1) (inc : H2) (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ), p.Prime → C*n ≤ log (log p) →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i*d ∈ E) →
        (E.card : ℝ) ≤ p * exp (-(n : ℝ)^2) := by
  induction k, hk using Nat.le_induction with
  | base => exact base_case base
  | succ k hk prev =>
    obtain ⟨A,hA,shorter⟩ := prev
    obtain ⟨B,hB,gain⟩ := inc k hk
    let C := 2*A+B
    have hC : 0 < C := by unfold C; positivity
    refine ⟨C,hC,?_⟩
    intro n
    induction n with
    | zero =>
      intro p hp _ E _
      let : Fact p.Prime := ⟨hp⟩
      have hc : E.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ E
      simpa using hc
    | succ n ih =>
      intro p hp scale E free
      rw [Nat.cast_succ] at scale ⊢
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have prevScale : A*((n : ℝ)+2) ≤ log (log p) := by
        apply le_trans _ scale
        unfold C
        nlinarith
      obtain ⟨P,sub,dis,pack,res⟩ := packing (by omega : 0 < k) E
      let T := P.biUnion id
      have rem := shorter (n+2) p hp (by push_cast; exact prevScale) (E \ T) res
      push_cast at rem
      have upper : 2 * ((E \ T).card : ℝ) ≤ p * exp (-((n : ℝ)+1)^2) := by
        have hl := mul_le_mul_of_nonneg_left (half_loss n) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
        linarith
      by_contra! bad
      have large : p * exp (-((n : ℝ)+1)^2) < 2 * (T.card : ℝ) := by
        have count : ((E \ T).card : ℝ) + T.card = E.card := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
        linarith
      have admissible : B*((n : ℝ)+1) ≤ log (log p) :=
        le_trans (mul_le_mul_of_nonneg_right (by unfold C; linarith : B ≤ C) (by positivity)) scale
      have noAP : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k+1 → a + i*d ∈ T := by
        rintro ⟨a,d,hd,h⟩
        exact free ⟨a,d,hd,fun i hi => sub (h i hi)⟩
      obtain ⟨M,b,r,hM,mp,hr,retained,boost⟩ :=
        gain n p hp admissible T ⟨P,rfl,dis,pack⟩ noAP large
      obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
      have nextScale : C*n ≤ log (log q) := by
        have comp : log (log M) ≤ log (log q) := by
          have pos : 1 < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
          exact log_le_log (log_pos pos) (log_le_log (by linarith)
            (by exact_mod_cast (show M ≤ q by omega)))
        have bc : B ≤ C := by unfold C; linarith
        linarith
      obtain ⟨F,card,hfree⟩ := window hp hq (by omega) lo mp T b r hr noAP
      have bound := ih q hq nextScale F hfree
      rw [card] at bound
      have le : (q : ℝ) ≤ 4 * M := by exact_mod_cast (show q ≤ 4*M by omega)
      exact boost.not_ge (bound.trans (mul_le_mul_of_nonneg_right le (exp_pos _).le))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R3_H2_R1.H2 := by
  intro base inc k hk
  obtain ⟨C,hC,bound⟩ := discrete base inc k (by omega)
  refine ⟨2, 1 / (2*C)^2, by norm_num, by positivity, ?_⟩
  have tend : Tendsto (fun p : ℕ => log (log (p : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [tend.eventually (eventually_ge_atTop (2*C))] with p hp
  intro prime E free
  let x := log (log (p : ℝ))
  change 2*C ≤ x at hp
  let n := ⌊x/C⌋₊
  have lower : C*n ≤ x := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (Nat.floor_le (div_nonneg (by linarith) hC.le))
  have upper : x < ((n : ℝ)+1)*C := (div_lt_iff₀ hC).mp (Nat.lt_floor_add_one (x/C))
  apply (bound n p prime lower E free).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  rw [Real.rpow_two]
  have hx : x/(2*C) ≤ n := by rw [div_le_iff₀ (by positivity)]; linarith
  have hs := pow_le_pow_left₀ (div_nonneg (show 0 ≤ x by linarith) (by positivity)) hx 2
  rw [div_pow] at hs
  change -((n : ℝ)^2) ≤ -(1 / (2*C)^2) * x^2
  rw [neg_mul, neg_le_neg_iff, one_div, ← div_eq_inv_mul]
  exact hs

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R3_H2_R1_H2_R1
