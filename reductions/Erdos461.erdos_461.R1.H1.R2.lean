import OMAReductions.R_Erdos461_erdos_461_R1

-- Reduction Erdos461.erdos_461.R1.H1.R2 of step Erdos461.erdos_461.R1.H1
-- Credit: @kumagi

/-!
# A shorter modulus for the distinct smooth component problem

For every fixed positive K and all sufficiently large t, there is a
modulus M with (log M)^(K+2) ≤ t^(K+1) such that congruent shifts
have label counts differing by at most 9t/K. The modulus is the lcm
through y = floor(t / 2^m), for m = floor(log₂(t)/(K+1)).

It suffices to discard the offsets hitting a first omitted prime power
in one of the two windows. On all remaining offsets equality of labels
in the other window implies equality here. Dyadic summation bounds the
loss uniformly, even when the shifts are arbitrarily large.

The Chebyshev input H1 is proved in prime_estimate. The remaining input
H2 allows a sparse exceptional set. The proof of test_of_uniform shows
that it is also necessary.
-/

namespace OMA.R_Erdos461_erdos_461_R1_H1_R2

open Finset Filter Erdos461

/-- A dyadic form of the Chebyshev upper bound. -/
def H1 : Prop := ∀ᶠ h : ℕ in atTop, ∀ x : ℕ, 2^h ≤ x →
    h * x.primeCounting ≤ 3*x

/-- A finite exceptional-set test. For just one K take B to be the
ceiling of exp(t^((K+1)/(K+2))). In some R consecutive blocks of
length B starting at zero, there are fewer than R exceptions to the
10/K lower bound. In particular one can try R = 1. -/
def H2 : Prop := ∃ K : ℕ, 0 < K ∧ ∀ᶠ t : ℕ in atTop,
    let B := ⌈Real.exp (((t:ℝ)^(K+1)) ^ ((↑(K+2 : ℕ) : ℝ)⁻¹))⌉₊
    ∃ R : ℕ, 0 < R ∧ ((range (R*B)).filter fun r => K * f r t < 10*t).card < R

lemma offset_card (n t : ℕ) :
    f n t = ((Icc 1 t).image fun i => smoothComponent t (n+i)).card := by
  have he : Icc (n+1) (n+t) = (Icc 1 t).image (fun i => n+i) := by
    ext x
    simp only [mem_Icc, mem_image]
    constructor
    · intro hx; exact ⟨x-n, by omega, by omega⟩
    · rintro ⟨i,hi,rfl⟩; omega
  rw [f, he, image_image]
  rfl

lemma factor_eq {a b t p : ℕ} (hp : p < t)
    (he : smoothComponent t a = smoothComponent t b) :
    a.factorization p = b.factorization p := by
  have perm := Nat.primeFactorsList_unique (l := a.primeFactorsList.filter (· < t))
    (n := smoothComponent t b) he
    (fun _ hx => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hx).1)
  have perm' := Nat.primeFactorsList_unique (l := b.primeFactorsList.filter (· < t))
    (n := smoothComponent t b) rfl
    (fun _ hx => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hx).1)
  have hc := List.perm_iff_count.mp (perm.trans perm'.symm) p
  have hd : decide (p < t) = true := by simp [hp]
  simpa only [List.count_filter (p := fun x : ℕ => decide (x < t)) hd, Nat.primeFactorsList_count_eq] using hc

/-- The congruent shift r need only avoid the first omitted power at
one offset to get the corresponding direction of divisibility. -/
lemma transfer {n r t y i j p : ℕ} (hy : 0 < y)
    (hr : r ≡ n [MOD (Icc 1 y).lcm id]) (hi : 0 < i) (hj : 0 < j)
    (hp : p.Prime) (hpt : p < t)
    (good : ¬ p^(Nat.log p y + 1) ∣ r+i)
    (he : smoothComponent t (n+i) = smoothComponent t (n+j)) :
    (r+i).factorization p ≤ (r+j).factorization p := by
  have hs : (r+i).factorization p ≤ Nat.log p y := by
    rw [hp.pow_dvd_iff_le_factorization (by omega)] at good
    omega
  have hd : p^((r+i).factorization p) ∣ (Icc 1 y).lcm id :=
    dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.pow_pos hp.pos, Nat.pow_le_of_le_log hy.ne' hs⟩)
  rw [← hp.pow_dvd_iff_le_factorization (by omega : r+j ≠ 0),
    (hr.add_right j).dvd_iff hd, hp.pow_dvd_iff_le_factorization (by omega : n+j ≠ 0),
    ← factor_eq hpt he, ← hp.pow_dvd_iff_le_factorization (by omega : n+i ≠ 0),
    ← (hr.add_right i).dvd_iff hd, hp.pow_dvd_iff_le_factorization (by omega : r+i ≠ 0)]

lemma good_eq {n r t y i j : ℕ} (hy : 0 < y)
    (hr : r ≡ n [MOD (Icc 1 y).lcm id]) (hi : 0 < i) (hj : 0 < j)
    (gi : ∀ p ∈ t.primesLE, ¬ p^(Nat.log p y + 1) ∣ r+i)
    (gj : ∀ p ∈ t.primesLE, ¬ p^(Nat.log p y + 1) ∣ r+j)
    (he : smoothComponent t (n+i) = smoothComponent t (n+j)) :
    smoothComponent t (r+i) = smoothComponent t (r+j) := by
  apply List.Perm.prod_eq
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : p.Prime ∧ p < t
  · have hm := Nat.mem_primesLE.mpr ⟨hp.2.le,hp.1⟩
    have hd : decide (p < t) = true := by simp [hp.2]
    rw [List.count_filter (p := fun x : ℕ => decide (x < t)) hd, List.count_filter (p := fun x : ℕ => decide (x < t)) hd, Nat.primeFactorsList_count_eq,
      Nat.primeFactorsList_count_eq]
    exact le_antisymm (transfer hy hr hi hj hp.1 hp.2 (gi p hm) he)
      (transfer hy hr hj hi hp.1 hp.2 (gj p hm) he.symm)
  have zero (a : ℕ) : p ∉ a.primeFactorsList.filter (· < t) := by
    intro h
    obtain ⟨hu,hv⟩ := List.mem_filter.mp h
    exact hp ⟨Nat.prime_of_mem_primeFactorsList hu, of_decide_eq_true hv⟩
  simp [List.count_eq_zero_of_not_mem, zero]

lemma compare_images (s e : Finset ℕ) (u v : ℕ → ℕ)
    (h : ∀ i ∈ s, i ∉ e → ∀ j ∈ s, j ∉ e → v i = v j → u i = u j) :
    (s.image u).card ≤ (s.image v).card + e.card := by
  classical
  let W := (s \ e).image u
  have rep (a : W) : ∃ i ∈ s \ e, u i = a.val := mem_image.mp a.property
  choose g hg he using rep
  have le : W.card ≤ (s.image v).card := by
    rw [← card_attach]
    refine card_le_card_of_injOn (fun a => v (g a)) ?_ ?_
    · exact fun a _ => mem_image_of_mem v (mem_sdiff.mp (hg a)).1
    · intro a _ b _ hab
      have ha := mem_sdiff.mp (hg a)
      have hb := mem_sdiff.mp (hg b)
      exact Subtype.ext ((he a).symm.trans ((h _ ha.1 ha.2 _ hb.1 hb.2 hab).trans (he b)))
  have sub : s.image u ⊆ W ∪ e.image u := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    by_cases he : i ∈ e
    · exact mem_union_right _ (mem_image_of_mem u he)
    exact mem_union_left _ (mem_image_of_mem u (mem_sdiff.mpr ⟨hi,he⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le card_image_le))


lemma count_offsets (r t q : ℕ) (hq : 0 < q) :
    ((Icc 1 t).filter fun i => q ∣ r+i).card ≤ t/q + 1 := by
  let S := (Icc 1 t).filter fun i => q ∣ r+i
  have div (i : ℕ) (hi : i ∈ S) : (r+i)/q*q = r+i :=
    Nat.div_mul_cancel (mem_filter.mp hi).2
  have hle : S.card ≤ (Icc (r/q+1) ((r+t)/q)).card := by
    refine card_le_card_of_injOn (fun i => (r+i)/q) ?_ ?_
    · intro i hi
      have ht := mem_Icc.mp (mem_filter.mp hi).1
      refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
      have hlt : r < (r+i)/q*q := by rw [div i hi]; omega
      exact (Nat.div_lt_iff_lt_mul hq).mpr hlt
    · intro i hi j hj he
      change (r+i)/q = (r+j)/q at he
      have hd := div i hi
      rw [he, div j hj] at hd
      omega
  rw [Nat.card_Icc, Nat.add_div hq] at hle
  change S.card ≤ _
  generalize t / q = b at *
  generalize r / q = a at *
  split at hle <;> omega

lemma one_sided (n r t y : ℕ) (hy : 0 < y) (hr : r ≡ n [MOD (Icc 1 y).lcm id]) :
    f r t ≤ f n t + ∑ p ∈ t.primesLE, (t / max (y+1) p + 1) := by
  let q := fun p : ℕ => p^(Nat.log p y + 1)
  let E := fun p => (Icc 1 t).filter fun i => q p ∣ r+i
  let B := t.primesLE.biUnion E
  have hb : B.card ≤ ∑ p ∈ t.primesLE, (t / max (y+1) p + 1) := by
    refine card_biUnion_le.trans (sum_le_sum fun p hp => ?_)
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hle : max (y+1) p ≤ q p := by
      refine max_le (Nat.lt_pow_succ_log_self hprime.one_lt y) ?_
      exact Nat.le_self_pow (by omega) _
    exact (count_offsets r t (q p) (by omega)).trans
      (Nat.add_le_add_right (Nat.div_le_div_left hle (by omega)) _)
  have clean (i : ℕ) (hi : i ∉ B) :
      ∀ p ∈ t.primesLE, ¬ p^(Nat.log p y + 1) ∣ r+i ∨ i ∉ Icc 1 t := by
    intro p hp
    by_contra! hf
    exact hi (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hf.2,hf.1⟩⟩)
  rw [offset_card, offset_card]
  refine le_trans (compare_images _ B _ _ ?_) (Nat.add_le_add_left hb _)
  intro i hi hbi j hj hbj he
  exact good_eq hy hr (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
    (fun p hp => (clean i hbi p hp).resolve_right (not_not.mpr hi))
    (fun p hp => (clean j hbj p hp).resolve_right (not_not.mpr hj)) he

lemma block_cost {t j h : ℕ} (bh : ∀ x : ℕ, 2^h ≤ x → h * x.primeCounting ≤ 3*x)
    (ht : 2^(h+j) ≤ t) (S : Finset ℕ) (sub : S ⊆ (t/2^j).primesLE)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, w p ≤ 2^(j+1)) :
    h * (∑ p ∈ S, w p) ≤ 6*t := by
  have hc : h * S.card ≤ 3 * (t/2^j) := by
    apply (Nat.mul_le_mul_left h (card_le_card sub)).trans
    rw [Nat.primesLE_card_eq_primeCounting]
    exact bh _ ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [← pow_add]))
  calc
    _ ≤ h * (∑ _p ∈ S, 2^(j+1)) := Nat.mul_le_mul_left _ (sum_le_sum hw)
    _ = h * S.card * 2^(j+1) := by rw [sum_const, smul_eq_mul, mul_assoc]
    _ ≤ 3 * (t/2^j) * 2^(j+1) := Nat.mul_le_mul_right _ hc
    _ = 6 * (t/2^j * 2^j) := by rw [pow_succ]; ring
    _ ≤ 6*t := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- Peel off one dyadic prime range at a time, keeping all smaller
primes together for the base case. -/
lemma all_blocks {t h m : ℕ} (bh : ∀ x : ℕ, 2^h ≤ x → h * x.primeCounting ≤ 3*x)
    (ht : 2^(h+m) ≤ t) :
    h * (∑ p ∈ t.primesLE, (t / max (t/2^m+1) p + 1)) ≤ (m+1) * (6*t) := by
  let w := fun p => t / max (t/2^m+1) p + 1
  have step (j : ℕ) (p : ℕ) (hp : t/2^(j+1) < max (t/2^m+1) p) : w p ≤ 2^(j+1) := by
    have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mp hp
    exact (Nat.div_lt_iff_lt_mul ((Nat.succ_pos _).trans_le (le_max_left _ _))).mpr (by rwa [mul_comm])
  have aux (k j : ℕ) (he : j+k = m) :
      h * (∑ p ∈ (t/2^j).primesLE, w p) ≤ (k+1)*(6*t) := by
    induction k generalizing j with
    | zero =>
      simp only [add_zero] at he
      subst j
      rw [zero_add, one_mul]
      refine block_cost bh ht _ (by exact le_rfl) w (fun p _ => step m p ?_)
      have he := Nat.div_le_div_left (show 2^m ≤ 2^(m+1) by
        exact Nat.pow_le_pow_right (by decide) (by omega)) (by positivity) (a := t)
      omega
    | succ k ih =>
      have hl : t/2^(j+1) ≤ t/2^j :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
      have sub := Nat.primesLE_mono hl
      rw [← sum_sdiff sub, Nat.mul_add]
      have hlt : 2^(h+j) ≤ t := (Nat.pow_le_pow_right (by decide) (by omega)).trans ht
      have bound := block_cost bh hlt _ (sdiff_subset (s := (t/2^j).primesLE)
        (t := (t/2^(j+1)).primesLE)) w (by
          intro p hp
          obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
          have hh := (Nat.mem_primesLE.mp hp).2
          have hgt : t/2^(j+1) < p := lt_of_not_ge fun h => hp' (Nat.mem_primesLE.mpr ⟨h,hh⟩)
          exact step j p (hgt.trans_le (le_max_right _ _)))
      have tail := ih (j+1) (by omega)
      exact (Nat.add_le_add bound tail).trans_eq (by ring)
  simpa only [pow_zero, Nat.div_one] using aux m 0 (by omega)


/-- The dyadic estimate follows from the existing Chebyshev bound. -/
lemma prime_estimate : H1 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le hp)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop 1] with b hb hb₁
  intro x hx
  have hbx : b < x := Nat.lt_two_pow_self.trans_le hx
  have he := h₀ x (by omega)
  rw [Nat.floor_natCast] at he
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog : (b:ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hx)
  have hx' : 1 < (x:ℝ) := by
    exact_mod_cast (show 1 < x by omega)
  have hm := (le_div_iff₀ (Real.log_pos hx')).mp he
  rw [h4] at hm
  have hr : (b:ℝ) * x.primeCounting ≤ 3 * x := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hm, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) x.primeCounting)]
  exact_mod_cast hr

lemma log_capacity (y r : ℕ) (hr : r < (Icc 1 y).lcm id) :
    Real.log ((r:ℝ)+1) ≤ 8*y := by
  have he : (r:ℝ)+1 ≤ (Nat.lcmUpto y : ℝ) := by
    exact_mod_cast (show r+1 ≤ Nat.lcmUpto y from hr)
  apply (Real.log_le_log (by positivity) he).trans
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg y)).trans
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (Nat.cast_nonneg _)

/-- Absorb the lcm constant and the rounding of the dyadic cutoff by
increasing the exponent from K/(K+1) to (K+1)/(K+2). -/
lemma power_margin (t y m K : ℕ) (ht : t < (2*2^m)^(K+1))
    (hy : y*2^m ≤ t) (hm : 16^(K+1)*8 ≤ 2^m) :
    (8*y)^(K+2) ≤ t^(K+1) := by
  have ha : y^(K+1) ≤ 2^(K+1) * t^K := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^m)^(K+1) by positivity)
    calc
      _ = (y*2^m)^(K+1) := (mul_pow _ _ _).symm
      _ ≤ t^(K+1) := Nat.pow_le_pow_left hy _
      _ = t^K*t := pow_succ _ _
      _ ≤ t^K*(2*2^m)^(K+1) := Nat.mul_le_mul_left _ ht.le
      _ = _ := by rw [mul_pow]; ring
  calc
    _ = 8^(K+1) * y^(K+1) * (8*y) := by rw [pow_succ (8*y) (K+1), mul_pow]
    _ ≤ 8^(K+1) * (2^(K+1) * t^K) * (8*y) := by gcongr
    _ = t^K * (y * (16^(K+1)*8)) := by
      rw [show (16:ℕ) = 8*2 by norm_num, mul_pow]; ring
    _ ≤ t^K*t := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left y hm).trans hy)
    _ = _ := (pow_succ _ _).symm


lemma modulus_bound (K : ℕ) (hk : 0 < K) (hp : H1) :
    ∀ᶠ t : ℕ in atTop, ∃ M : ℕ, 0 < M ∧
      Real.log (M:ℝ) ^ (K+2) ≤ (t:ℝ) ^ (K+1) ∧
      ∀ n r : ℕ, r ≡ n [MOD M] → K * f r t ≤ K * f n t + 9*t := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hp
  let B := max (b+2) (16^(K+1)*8)
  filter_upwards [eventually_ge_atTop (2^(B*(K+1)))] with t ht
  let m := Nat.log 2 t / (K+1)
  have hm : B ≤ m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K+1)).mpr (Nat.le_log_of_pow_le (by decide) ht)
  have hm₂ : 2 ≤ m := by unfold B at hm; omega
  have hb' : b ≤ K*m :=
    le_trans (by unfold B at hm; omega : b ≤ m) (Nat.le_mul_of_pos_left m hk)
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hlo : 2^(K*m+m) ≤ t := by
    rw [show K*m+m = m*(K+1) by ring]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 ht₀.ne')
  have hhi : t < (2*2^m)^(K+1) := by
    rw [← pow_succ', ← pow_mul]
    have hlt : Nat.log 2 t < (m+1)*(K+1) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < K+1)).mp (show m < m+1 by omega)
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).trans_le
      (Nat.pow_le_pow_right (by decide) hlt)
  let y := t / 2^m
  have hy : 0 < y := by
    change 1 ≤ t / 2^m
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^m)).mpr
    rw [one_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hlo
  refine ⟨Nat.lcmUpto y, Nat.lcmUpto_pos y, ?_, ?_⟩
  · have hcap : Real.log (Nat.lcmUpto y : ℝ) ≤ 8*y := by
      have hle := log_capacity y (Nat.lcmUpto y - 1) (Nat.sub_lt (Nat.lcmUpto_pos y) (by decide))
      have hh : ((Nat.lcmUpto y - 1 : ℕ) : ℝ) + 1 = Nat.lcmUpto y := by
        exact_mod_cast Nat.sub_add_cancel (Nat.lcmUpto_pos y)
      rwa [hh] at hle
    have hpos : 0 ≤ Real.log (Nat.lcmUpto y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.lcmUpto_pos y : 1 ≤ Nat.lcmUpto y))
    apply (pow_le_pow_left₀ hpos hcap (K+2)).trans
    have hm' : 16^(K+1)*8 ≤ 2^m := by
      exact (le_trans (le_max_right _ _) hm).trans Nat.lt_two_pow_self.le
    exact_mod_cast power_margin t y m K hhi (Nat.div_mul_le_self _ _) hm'
  · intro n r hr
    have he := Nat.mul_le_mul_left m (Nat.mul_le_mul_left K (one_sided n r t y hy hr))
    have hs := all_blocks (m := m) (hb _ hb') hlo
    have hcost : (m+1)*(6*t) ≤ m*(9*t) := by
      nlinarith only [Nat.mul_le_mul_right t hm₂]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    change K*m*(∑ p ∈ t.primesLE, (t / max (y+1) p + 1)) ≤ _ at hs
    linarith only [he,hs,hcost]


lemma capacity_to_height {K t M : ℕ} (hM : 0 < M)
    (hcap : Real.log (M:ℝ) ^ (K+2) ≤ (t:ℝ) ^ (K+1)) :
    M ≤ ⌈Real.exp (((t:ℝ)^(K+1)) ^ ((↑(K+2 : ℕ) : ℝ)⁻¹))⌉₊ := by
  have hpos : 0 ≤ Real.log (M:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hM : 1 ≤ M))
  have hlog : Real.log (M:ℝ) ≤ ((t:ℝ)^(K+1)) ^ ((↑(K+2 : ℕ) : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos hpos (by positivity) (by positivity)).mpr
    rwa [Real.rpow_natCast]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : 0 < (M:ℝ))] at he
  exact (Nat.cast_le (α := ℝ)).mp (he.trans (Nat.le_ceil _))

/-- A single bad shift forces an entire residue class of bad shifts
at the relaxed threshold. Count the first R representatives. -/
lemma amplify {n t K M B : ℕ} (hM : 0 < M) (hMB : M ≤ B)
    (hcomp : ∀ n r : ℕ, r ≡ n [MOD M] → K * f r t ≤ K * f n t + 9*t)
    (hbad : K * f n t < t) (R : ℕ) :
    R ≤ ((range (R*B)).filter fun r => K * f r t < 10*t).card := by
  let g := fun j : ℕ => n%M + j*M
  have hinj : Function.Injective g := by
    intro i j he
    exact Nat.mul_right_cancel hM (Nat.add_left_cancel he)
  have sub : (range R).image g ⊆ (range (R*B)).filter fun r => K * f r t < 10*t := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    have hrem : g j ≡ n [MOD M] := by
      unfold g Nat.ModEq
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · calc
        g j < (j+1)*M := by
          unfold g
          rw [Nat.add_mul, one_mul]
          have := Nat.mod_lt n hM
          omega
        _ ≤ R*B := Nat.mul_le_mul (mem_range.mp hj) hMB
    · have := hcomp n (g j) hrem
      omega
  simpa only [card_image_of_injective _ hinj, card_range] using card_le_card sub

/-- The exceptional-set test is necessary as well. Any uniform positive
constant works after choosing K sufficiently large, with R = 1. -/
lemma test_of_uniform {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, c * (t:ℝ) ≤ (f n t : ℝ)) : H2 := by
  obtain ⟨K,hk⟩ := exists_nat_gt (10/c)
  have hk' : 0 < K := by exact_mod_cast (show (0:ℝ) < K from (by positivity : (0:ℝ) < 10/c).trans hk)
  refine ⟨K,hk',?_⟩
  filter_upwards [h] with t ht
  have good (r : ℕ) : 10*t ≤ K * f r t := by
    have he := (div_lt_iff₀ hc).mp hk
    have H : 10*(t:ℝ) ≤ (K:ℝ) * f r t := by
      linarith only [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) t),
        mul_le_mul_of_nonneg_left (ht r) (Nat.cast_nonneg (α := ℝ) K)]
    exact_mod_cast H
  refine ⟨1,by decide,?_⟩
  simp [show ∀ r, ¬ K * f r t < 10*t from fun r => (good r).not_gt]

theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R1.H1 := by
  rintro hp ⟨K,hk,low⟩
  refine ⟨1/(K:ℝ), by positivity, ?_⟩
  filter_upwards [modulus_bound K hk hp, low] with t h hlow
  intro n
  obtain ⟨M,hM,hcap,hcomp⟩ := h
  obtain ⟨R,_,hR⟩ := hlow
  have hu : t ≤ K * f n t := by
    by_contra! hn
    exact hR.not_ge (amplify hM (capacity_to_height hM hcap) hcomp hn R)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast hu

end OMA.R_Erdos461_erdos_461_R1_H1_R2
