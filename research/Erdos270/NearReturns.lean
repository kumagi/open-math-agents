import ScaledTerms

/-! Irrationality from monotone orders that return arbitrarily late near the index. -/

namespace Erdos270NearReturns

open Finset Filter Plateau270 Erdos270Records Erdos270Offsets Erdos270Scaled

noncomputable def nearWindowCost (J : ℕ) : ℝ :=
  (2:ℝ)^J * (1+(J:ℝ)*((2*J:ℕ):ℝ)*(5*((2*J:ℕ):ℝ)+2)^J)

private theorem late_dvd {n i : ℕ} {f : ℕ → ℕ} (hi : n ≤ i+1) (hf : i+1+f (i+1) ≤ 2*n) :
    P i (f (i+1)) ∣ dd n := by
  rw [P_eq_prod]
  by_cases hn : n=0
  · simp [hn] at hf
  have hdn : dd n = ∏ j ∈ Icc (n+1) (2*n), j := by
    have hl : n-1+2=n+1 := by omega
    have hh : n-1+1+n=2*n := by omega
    calc
      dd n=P (n-1) n := by rw [dd_asc,P,hl]
      _ = _ := by rw [P_eq_prod,hl,hh]
  rw [hdn]
  apply prod_dvd_prod_of_subset
  intro j hj
  simp only [mem_Icc] at hj ⊢
  omega

private theorem window_error (J n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < J-1)
    (hf : f (i+n+1) ≤ i+n+1) :
    ∃ z : ℤ, 0 ≤ (2:ℝ)^J*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ∧
      (2:ℝ)^J*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ≤
        (2:ℝ)^J*((2*J:ℕ):ℝ)*(5*((2*J:ℕ):ℝ)+2)^J/(2*(n:ℝ)+1) := by
  by_cases hc : i+n+1+f (i+n+1) ≤ 2*n
  · have hd : P (i+n) (f (i+n+1)) ∣ dd n := late_dvd (by omega) hc
    have hP : (0:ℝ) < P (i+n) (f (i+n+1)) := by exact_mod_cast ppos _ _
    have he : (((dd n / P (i+n) (f (i+n+1)):ℕ):ℝ)) =
        (dd n:ℝ)/P (i+n) (f (i+n+1)) := Nat.cast_div hd hP.ne'
    refine ⟨(2:ℤ)^J*(dd n / P (i+n) (f (i+n+1)):ℕ),?_⟩
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,he,term]
    have hzero : (2:ℝ)^J*(dd n:ℝ)*(P (i+n) (f (i+n+1)):ℝ)⁻¹-
        2^J*((dd n:ℝ)/P (i+n) (f (i+n+1)))=0 := by ring
    rw [hzero]
    constructor <;> positivity
  · obtain ⟨z,hz0,hz1⟩ := scaled_polynomial_error_by_degree J (2*J) J n f i
      (by omega) (by omega) ⟨hf,by omega⟩
      ((positive_top_cardinality (by omega)).trans (by omega))
    exact ⟨z,hz0,hz1.trans_eq (by ring)⟩

private theorem bound_constant_tail (n a : ℕ) (hn : 0 < n) (ha : n ≤ a+1) :
    (dd n:ℝ)*tail a (n-1) ≤ 1/(n:ℝ) := by
  have hD : dd n ≤ P a n := by
    rw [dd_asc,P]
    exact Nat.ascFactorial_le n (by omega)
  have hD' : (dd n:ℝ) ≤ P a n := by exact_mod_cast hD
  unfold tail den
  rw [show n-1+1=n by omega,Nat.cast_mul,← div_eq_mul_inv]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < P a n := by exact_mod_cast ppos _ _
  apply (div_le_div_iff₀ (mul_pos hn' hp) hn').mpr
  nlinarith [mul_le_mul_of_nonneg_right hD' hn'.le]

/-- It suffices to be near the index after arbitrarily late short windows. -/
theorem irrational_of_near_index_windows (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ n)
    (hwin : ∃ᶠ m : ℕ in atTop, ∃ J : ℕ, 0 < J ∧ m+1 ≤ f (m+J) ∧
      nearWindowCost J < (m:ℝ)) :
    Irrational (Erdos270.series f) := by
  rintro ⟨q,hq⟩
  let t := fun i => term i (f (i+1))
  have hqt : (q:ℝ) = ∑' i, t i := hq.trans (by
    unfold Erdos270.series t term
    simp only [P_eq_prod,Nat.cast_prod])
  have tpos (i : ℕ) : 0 < t i := inv_pos.mpr (by exact_mod_cast ppos _ _)
  have hsum : Summable t := by
    obtain ⟨a,ha,J,_,hpoint,_⟩ := frequently_atTop.mp hwin 2
    apply (summable_nat_add_iff (a+J)).mp
    apply (constant_tail (a+J) 0).summable.of_nonneg_of_le (fun i => (tpos _).le)
    intro i
    have hle := hf (show a+J ≤ i+(a+J)+1 by omega)
    exact (anti _).antitone (show 2 ≤ f (i+(a+J)+1) by omega)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hu
  let A := q.den * ∏ i ∈ range K, P i (f (i+1))
  have hA : 0 < A := Nat.mul_pos q.den_pos (prod_pos fun i _ => ppos _ _)
  obtain ⟨n,hn,J,hJ,hpoint,hsmall⟩ := frequently_atTop.mp hwin (K+A+2)
  let W := J-1
  have hW : W+1=J := by dsimp [W]; omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hAd : A ∣ dd n := fixed_dvd_dd hA (by omega)
  have hP (i : ℕ) (hi : i < n) : P i (f (i+1)) ∣ dd n := by
    by_cases he : i < K
    · exact ((dvd_prod_of_mem (fun x => P x (f (x+1))) (mem_range.mpr he)).trans
        (dvd_mul_left _ _)).trans hAd
    · have ht : f (i+1) ≤ i+1 := hK _ (by omega)
      have hd : P i (f (i+1)) ∣ dd (i+1) := by
        rw [P,dd_asc]
        exact asc_length_dvd _ _ _ ht
      exact hd.trans (dd_dvd (by omega))
  obtain ⟨u,hu⟩ : q.den ∣ dd n := (dvd_mul_right _ _).trans hAd
  obtain ⟨v,hv⟩ : ∑ i ∈ range n, (dd n:ℝ)*t i ∈ (Int.castRingHom ℝ).range :=
    sum_mem fun i hi => ⟨(dd n / P i (f (i+1)) : ℕ), by
      rw [eq_intCast,Int.cast_natCast,Nat.cast_div (hP i (mem_range.mp hi))
        (by exact_mod_cast (ppos i (f (i+1))).ne')]
      rfl⟩
  rw [eq_intCast] at hv
  have hpre := (hsum.mul_left (dd n:ℝ)).sum_add_tsum_nat_add n
  simp only [tsum_mul_left] at hpre
  rw [← hv,← hqt] at hpre
  have hrat := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
  have hD : (dd n:ℝ)=q.den*u := by exact_mod_cast hu
  push_cast at hrat
  have hInt : (dd n:ℝ)*∑' i, t (i+n) = ((u*q.num-v:ℤ):ℝ) := by
    push_cast
    linear_combination hpre + (q:ℝ)*hD + (u:ℝ)*hrat
  let X := (2:ℝ)^J*(dd n:ℝ)
  have hX : 0 < X := mul_pos (by positivity) (by exact_mod_cast dd_pos n)
  let L := (2:ℝ)^J*((2*J:ℕ):ℝ)*(5*((2*J:ℕ):ℝ)+2)^J
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hpoints (i : ℕ) (hi : i < W) := window_error J n f i hi (hK _ (by omega))
  choose z hz using hpoints
  let zval (i : ℕ) : ℤ := if hi : i < W then z i hi else 0
  let window := ∑ i ∈ range W, (X*t (i+n)-(zval i:ℝ))
  have winLo : 0 ≤ window := by
    apply sum_nonneg
    intro i hi
    simpa [zval,mem_range.mp hi] using (hz i (mem_range.mp hi)).1
  have winHi : window ≤ ((J:ℝ)*L)/n := by
    have h := sum_le_sum (s := range W) fun i hi => (show X*t (i+n)-(zval i:ℝ) ≤
         L/(2*(n:ℝ)+1) by simpa [zval,mem_range.mp hi,X,L,t] using (hz i (mem_range.mp hi)).2)
    simp only [sum_const,card_range,nsmul_eq_mul] at h
    refine h.trans ?_
    have hWJ : (W:ℝ) ≤ J := by exact_mod_cast (show W ≤ J by omega)
    have hdiv := div_le_div_of_nonneg_left hL hn' (by linarith : (n:ℝ) ≤ 2*n+1)
    apply (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (W:ℝ))).trans
    calc
      (W:ℝ)*(L/n) ≤ (J:ℝ)*(L/n) :=
        mul_le_mul_of_nonneg_right hWJ (div_nonneg hL hn'.le)
      _ = _ := (mul_div_assoc _ _ _).symm
  let far := fun i => X*t (i+W+n)
  have farSum : Summable far := by
    have hh := ((summable_nat_add_iff (W+n)).mpr hsum).mul_left X
    simpa only [far,Nat.add_assoc] using hh
  have farLo : 0 < ∑' i, far i :=
    farSum.tsum_pos (fun i => (mul_pos hX (tpos _)).le) 0 (mul_pos hX (tpos _))
  have hconst : Summable (fun i => X*term (i+(W+n)) ((n-1)+2)) :=
    (constant_tail (W+n) (n-1)).summable.mul_left X
  have farHi : (∑' i, far i) ≤ (2:ℝ)^J/n := by
    have hh := farSum.tsum_le_tsum (fun i => show far i ≤ X*term (i+(W+n)) ((n-1)+2) by
      unfold far t
      rw [Nat.add_assoc]
      apply mul_le_mul_of_nonneg_left _ hX.le
      apply (anti _).antitone
      have hm := hf (show n+J ≤ i+(W+n)+1 by omega)
      omega) hconst
    have hcval : (∑' i, X*term (i+(W+n)) ((n-1)+2))=X*tail (W+n) (n-1) := by
      rw [tsum_mul_left,(constant_tail (W+n) (n-1)).tsum_eq]
    rw [hcval] at hh
    refine hh.trans ?_
    unfold X
    rw [mul_assoc,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using bound_constant_tail n (W+n) (by omega) (by omega)) (by positivity)
  have hsplit := (((summable_nat_add_iff n).mpr hsum).mul_left X).sum_add_tsum_nat_add W
  change (∑ i ∈ range W, X*t (i+n)) + (∑' i, far i) = ∑' i, X*t (i+n) at hsplit
  have htsum : (∑' i, X*t (i+n))=(((2:ℤ)^J*(u*q.num-v):ℤ):ℝ) := by
    rw [tsum_mul_left]
    dsimp [X]
    rw [mul_assoc,hInt]
    push_cast
    ring
  rw [htsum] at hsplit
  let b : ℤ := (2:ℤ)^J*(u*q.num-v) - ∑ i ∈ range W, zval i
  have hb : (b:ℝ) = window+∑' i, far i := by
    dsimp [b,window]
    push_cast at hsplit ⊢
    rw [sum_sub_distrib]
    linear_combination -hsplit
  have hlo : (0:ℝ) < b := by rw [hb]; linarith
  have hhi : (b:ℝ) < 1 := by
    rw [hb]
    apply (add_le_add winHi farHi).trans_lt
    rw [← add_div]
    apply (div_lt_one hn').mpr
    refine (le_of_eq ?_).trans_lt hsmall
    dsimp [L,nearWindowCost]
    ring
  have hi0 : 0 < b := by exact_mod_cast hlo
  have hi1 : b < 1 := by exact_mod_cast hhi
  omega

/-- Any fixed deficit bound at infinitely many indices suffices for monotone orders. -/
theorem irrational_of_frequent_bounded_deficit (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (C : ℕ)
    (hclose : ∃ᶠ n in atTop, n ≤ f n+C) : Irrational (Erdos270.series f) := by
  apply irrational_of_near_index_windows f hf hu
  let J := C+1
  let bound := nearWindowCost J
  obtain ⟨H,hH⟩ := exists_nat_gt bound
  apply frequently_atTop.mpr
  intro T
  obtain ⟨n,hn,hp⟩ := frequently_atTop.mp hclose (T+H+J)
  let m := n-J
  have hm : m+J=n := by dsimp [m]; omega
  refine ⟨m,by dsimp [m]; omega,J,by dsimp [J]; omega,?_,?_⟩
  · rw [hm]
    dsimp [m,J] at *
    omega
  · change bound < (m:ℝ)
    exact hH.trans_le (by exact_mod_cast (show H ≤ m by dsimp [m]; omega))

end Erdos270NearReturns

#print axioms Erdos270NearReturns.irrational_of_near_index_windows
#print axioms Erdos270NearReturns.irrational_of_frequent_bounded_deficit
