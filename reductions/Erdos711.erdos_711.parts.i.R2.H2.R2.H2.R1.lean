import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R2

/-! # A localized projection criterion for the large-prime step of Erdős 711(i) -/
-- Credit: @kumagi

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2_H2_R1

open Filter Finset

/-
Lift each demand to its last multiple at most n. In a block, the first
multiple after r and the lifted step specify a line. Restrict both parameters
to a box of side (n+1)/K. We only need one projection with a small nonempty
fiber on each nonempty subfamily of this box. Peeling charges K per tagged
point, with K possible layer tags and K² boxes. The lift costs another K.
Using K^5 disjoint blocks absorbs all of these losses.
-/

/-- Finite peeling of low multiplicity fibers. -/
def H1 : Prop :=
  ∀ (I V : Finset ℕ) (f : ℕ → ℕ → ℕ) (K : ℕ),
    (∀ W ⊆ V, W.Nonempty → ∃ i ∈ I, ∃ d ∈ W,
      (W.filter fun e => f i e = f i d).card ≤ K) →
    V.card ≤ (∑ i ∈ I, (V.image (f i)).card) * K

/-- Exclude an everywhere-rich family of lines in a single parameter box.
The layers are tagged: only coincidences at the same index count. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/12 → ∀ᶠ n : ℕ in atTop,
    let K := ⌊(n:ℝ)^ε⌋₊
    ∀ r a b : ℕ, ∀ V : Finset ℕ, K^2 < V.card →
      (∀ d ∈ V, n < 2*d ∧ d ≤ n ∧
        (∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) ∧
        K*d/(n+1) = a ∧ K*((r/d+1)*d-r)/(n+1) = b) →
      ∃ j < K, ∃ d ∈ V, (V.filter fun e => (r/e+1+j)*e = (r/d+1+j)*d).card ≤ K

lemma lift_bound (n D : ℕ) (U : Finset ℕ) (h : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n)
    (hτ : ∀ m ∈ Icc 1 n, m.divisors.card ≤ D) :
    U.card ≤ (U.image (fun d => n / d * d)).card * D := by
  rw [mul_comm]
  apply card_le_mul_card_image
  intro m hm
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
  have hd' := (h d hd).2
  have hpos : 0 < n / d * d := by
    have := Nat.lt_div_mul_add (a := n) (h d hd).1
    omega
  apply le_trans _ (hτ _ (mem_Icc.mpr ⟨hpos, Nat.div_mul_le_self n d⟩))
  apply card_le_card
  intro e he
  refine Nat.mem_divisors.mpr ⟨?_, hpos.ne'⟩
  rw [← (mem_filter.mp he).2]
  exact dvd_mul_left _ _

/-- At a fixed line, different layers have disjoint sets of other lines
through the indicated point. -/
lemma fan (r K : ℕ) (V : Finset ℕ) (hv : V.Nonempty)
    (h : ∀ j < K, ∀ d ∈ V, K < (V.filter fun e => (r/e+1+j)*e = (r/d+1+j)*d).card) :
    K^2 < V.card := by
  obtain ⟨d,hd⟩ := hv
  let T (j : ℕ) := (V.filter fun e => (r/e+1+j)*e = (r/d+1+j)*d).erase d
  have hp : (range K : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun e hi hj => ?_
    have hne := (mem_erase.mp hi).1
    have hi' := (mem_filter.mp (mem_erase.mp hi).2).2
    have hj' := (mem_filter.mp (mem_erase.mp hj).2).2
    have hz : ((i:ℤ)-j)*((e:ℤ)-d) = 0 := by
      have hiZ := congrArg (Nat.cast : ℕ → ℤ) hi'
      have hjZ := congrArg (Nat.cast : ℕ → ℤ) hj'
      simp only [Nat.cast_mul, Nat.cast_add] at hiZ hjZ
      linear_combination hiZ - hjZ
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact hij (by omega)
    · exact hne (by omega)
  have hsub : (range K).biUnion T ⊆ V.erase d := by
    intro e he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1,(mem_filter.mp (mem_erase.mp hj).2).1⟩
  calc
    K^2 = ∑ _j ∈ range K, K := by simp [sq]
    _ ≤ ∑ j ∈ range K, (T j).card := by
      apply sum_le_sum
      intro j hj
      have hm := h j (mem_range.mp hj) d hd
      dsimp [T]
      rw [card_erase_of_mem (s := V.filter fun e => (r/e+1+j)*e = (r/d+1+j)*d)
        (a := d) (mem_filter.mpr ⟨hd,rfl⟩)]
      omega
    _ = ((range K).biUnion T).card := (card_biUnion hp).symm
    _ ≤ (V.erase d).card := card_le_card hsub
    _ < V.card := card_erase_lt_of_mem hd

lemma block (K n r : ℕ) (hK : 0 < K) (peel : H1)
    (low : ∀ a b : ℕ, ∀ V : Finset ℕ, K^2 < V.card →
      (∀ d ∈ V, n < 2*d ∧ d ≤ n ∧
        (∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) ∧
        K*d/(n+1) = a ∧ K*((r/d+1)*d-r)/(n+1) = b) →
      ∃ j < K, ∃ d ∈ V, (V.filter fun e => (r/e+1+j)*e = (r/d+1+j)*d).card ≤ K)
    (U : Finset ℕ) (hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p)
    (hτ : ∀ m ∈ Icc 1 n, m.divisors.card ≤ K) :
    U.card ≤ K^5 * ((Icc (r+1) (r+n*K)).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  let Y := (Icc (r+1) (r+n*K)).filter fun y => ∃ d ∈ U, d ∣ y
  let V := U.image fun d => n/d*d
  let box (d : ℕ) := (K*d/(n+1), K*((r/d+1)*d-r)/(n+1))
  let f (j d : ℕ) := (r/d+1+j)*d
  have hv : ∀ d ∈ V, n < 2*d ∧ d ≤ n ∧
      (∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) ∧ ∃ e ∈ U, e ∣ d := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    obtain ⟨he1,hen,p,hp,hpe,hpn⟩ := hU e he
    have he' : e ∣ n/e*e := dvd_mul_left _ _
    have ht := Nat.lt_div_mul_add (a := n) he1
    have hle := Nat.le_of_dvd (by omega : 0 < n/e*e) he'
    exact ⟨by omega, Nat.div_mul_le_self n e, ⟨p,hp,hpe.trans he',hpn⟩,e,he,he'⟩
  have hbox : ∀ d ∈ V, box d ∈ range K ×ˢ range K := by
    intro d hd
    have hd' := (hv d hd).2.1
    have ht (x : ℕ) (hx : x ≤ n) : K*x/(n+1) < K :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left (by omega) hK)
    refine mem_product.mpr ⟨mem_range.mpr (ht d hd'), mem_range.mpr (ht _ ?_)⟩
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self r d
    omega
  have hproj : ∀ j ∈ range K, ∀ d ∈ V, f j d ∈ Y := by
    intro j hj d hd
    obtain ⟨hhi,hdn,_,e,he,hed⟩ := hv d hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,e,he,hed.trans (dvd_mul_left _ _)⟩
    have hj' := mem_range.mp hj
    have ht := Nat.lt_div_mul_add (a := r) (by omega : 0 < d)
    have hu := Nat.div_mul_le_self r d
    have hb := Nat.mul_le_mul (show j+1 ≤ K by omega) hdn
    rw [Nat.mul_comm K n] at hb
    have hl := Nat.mul_le_mul_right d (show 1 ≤ j+1 by omega)
    rw [one_mul] at hl
    dsimp [f]
    rw [show r/d+1+j = r/d+(j+1) by omega, Nat.add_mul]
    omega
  have hcount : V.card ≤ (K * Y.card * K) * (range K ×ˢ range K).card := by
    apply card_le_mul_card_image_of_maps_to hbox
    intro c _
    let W := V.filter fun d => box d = c
    have hW : W ⊆ V := filter_subset _ _
    apply le_trans (peel (range K) W f K ?_)
    · apply Nat.mul_le_mul_right
      calc
        _ ≤ ∑ _j ∈ range K, Y.card := by
          apply sum_le_sum
          intro j hj
          apply card_le_card
          intro y hy
          obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
          exact hproj j hj d (hW hd)
        _ = K * Y.card := by simp
    · intro T hT hne
      have hparam (d : ℕ) (hd : d ∈ T) := (mem_filter.mp (hT hd)).2
      by_contra hbad
      have hrich : ∀ j < K, ∀ d ∈ T, K < (T.filter fun e => f j e = f j d).card := by
        intro j hj d hd
        exact lt_of_not_ge fun hc => hbad ⟨j,mem_range.mpr hj,d,hd,hc⟩
      obtain ⟨j,hj,d,hd,hsmall⟩ := low c.1 c.2 T (fan r K T hne hrich) (by
        intro d hd
        obtain ⟨h1,h2,h3,_⟩ := hv d (hW (hT hd))
        exact ⟨h1,h2,h3,congrArg Prod.fst (hparam d hd),congrArg Prod.snd (hparam d hd)⟩)
      exact (hrich j hj d hd).not_ge hsmall
  rw [card_product, card_range] at hcount
  calc
    U.card ≤ V.card * K := lift_bound n K U (fun d hd => ⟨(hU d hd).1,(hU d hd).2.1⟩) hτ
    _ ≤ K^5 * Y.card := (Nat.mul_le_mul_right K hcount).trans (by exact le_of_eq (by ring))

lemma peel : H1 := by
  classical
  intro I V f K
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro h
    by_cases hv : V.Nonempty
    · obtain ⟨i,hi,d,hd,hm⟩ := h V (Subset.refl _) hv
      let S := V.filter fun e => f i e = f i d
      have hs : S ⊆ V := filter_subset _ _
      have hs' : S.Nonempty := ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
      have ht : V \ S ⊆ V := sdiff_subset
      have hind := ih _ (sdiff_ssubset hs hs') (fun W hW => h W (hW.trans ht))
      have hlt : (∑ j ∈ I, ((V \ S).image (f j)).card) < ∑ j ∈ I, (V.image (f j)).card := by
        refine sum_lt_sum (fun j _ => card_le_card (image_subset_image ht)) ⟨i,hi,?_⟩
        apply card_lt_card
        apply (ssubset_iff_of_subset (image_subset_image ht)).mpr
        refine ⟨f i d, mem_image_of_mem _ hd, ?_⟩
        intro hx
        obtain ⟨e,he,heq⟩ := mem_image.mp hx
        exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,heq⟩)
      rw [← card_sdiff_add_card_eq_card hs]
      apply le_trans (Nat.add_le_add hind hm)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right K hlt
    · simp [not_nonempty_iff_eq_empty.mp hv]

lemma stack (L B r : ℕ) (U : Finset ℕ)
    (h : ∀ s : ℕ, U.card ≤ B * ((Icc (s+1) (s+L)).filter fun y => ∃ d ∈ U, d ∣ y).card)
    (t : ℕ) :
    t*U.card ≤ B * ((Icc (r+1) (r+L*t)).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    let P (y : ℕ) := ∃ d ∈ U, d ∣ y
    let A := (Icc (r+1) (r+L*t)).filter P
    let C := (Icc (r+L*t+1) (r+L*t+L)).filter P
    have hd : Disjoint A C := by
      refine disjoint_left.mpr fun y hy hz => ?_
      have := (mem_Icc.mp (mem_filter.mp hy).1).2
      have := (mem_Icc.mp (mem_filter.mp hz).1).1
      omega
    have hs : A ∪ C ⊆ (Icc (r+1) (r+L*(t+1))).filter P := by
      intro y hy
      rw [Nat.mul_succ]
      rcases mem_union.mp hy with ha | hc
      · obtain ⟨ha,hp⟩ := mem_filter.mp ha
        obtain ⟨ha,hb⟩ := mem_Icc.mp ha
        exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp⟩
      · obtain ⟨hc,hp⟩ := mem_filter.mp hc
        obtain ⟨ha,hb⟩ := mem_Icc.mp hc
        exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp⟩
    rw [Nat.succ_mul]
    apply le_trans _ (Nat.mul_le_mul_left B (card_le_card hs))
    rw [card_union_of_disjoint hd, Nat.mul_add]
    exact Nat.add_le_add ih (h _)

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2.H2 := by
  intro hpeel hbox δ hδ hδ'
  let ε := δ/6
  have he : 0 < ε := by dsimp [ε]; positivity
  have he' : ε ≤ 1/12 := by dsimp [ε]; linarith
  filter_upwards [hbox ε he he',
    OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2.DivisorGrowth.uniform ε he,
    eventually_ge_atTop (1 : ℕ)] with n hlow hτ hn
  let K := ⌊(n:ℝ)^ε⌋₊
  let q := ⌊(n:ℝ)^δ⌋₊
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 < K := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hn' he.le)
  have hq : K^6 ≤ q := by
    apply Nat.le_floor
    rw [Nat.cast_pow, show δ = ε * ((6:ℕ):ℝ) by dsimp [ε]; norm_num,
      Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  have ht : ∀ m ∈ Icc 1 n, m.divisors.card ≤ K := by
    intro m hm
    obtain ⟨hm1,hmn⟩ := mem_Icc.mp hm
    apply Nat.le_floor
    exact hτ m hm1 (hmn.trans (by nlinarith [Nat.mul_le_mul_left (n*n) hn]))
  intro _ _ r _ _ U hU _ _ _
  have ha := stack (n*K) (K^5) r U (fun s => block K n s hk hpeel (hlow s) U hU ht) (K^5)
  apply le_trans (Nat.le_of_mul_le_mul_left ha (by positivity : 0 < K^5))
  apply card_le_card
  intro y hy
  obtain ⟨hy,hp⟩ := mem_filter.mp hy
  obtain ⟨h1,h2⟩ := mem_Icc.mp hy
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans (Nat.add_le_add_left ?_ r)⟩,hp⟩
  rw [show n*K*K^5 = n*K^6 by ring]
  exact Nat.mul_le_mul_left n hq

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2_H2_R1
