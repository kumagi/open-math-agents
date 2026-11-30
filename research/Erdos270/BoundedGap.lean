import ScaledTerms

/-! Irrationality with a bounded variable deficit for Erdős Problem 270. -/

namespace Erdos270BoundedGap

open Finset Filter Plateau270 Erdos270Records Erdos270Offsets Erdos270Scaled

private theorem dd_le_order {i j : ℕ} {f : ℕ → ℕ} (hi : j ≤ i+1)
    (hf : j ≤ f (i+1)) : dd j ≤ P i (f (i+1)) := by
  rw [dd_asc]
  exact (Nat.ascFactorial_le j (by omega : j+1 ≤ i+2)).trans
    (Nat.le_of_dvd (ppos _ _) (asc_length_dvd (i+2) j (f (i+1)) hf))

private theorem coefficient_gap (C n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < C)
    (hf : f (i+n+1) ≤ i+n+1 ∧ i+n+1 ≤ f (i+n+1)+C) :
    ∃ z : ℤ, 0 ≤ (2:ℝ)^C*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ∧
      (2:ℝ)^C*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ≤
        (2:ℝ)^C * ((C:ℝ)*(5*(C:ℝ)+2)^C/(2*(n:ℝ)+1)) := by
  let c := i+n+1-f (i+n+1)
  obtain ⟨z,hz0,hz1⟩ := bounded_error (n := n) (j := i+1) (c := c) (bound := C)
    (by omega) (by dsimp [c]; omega)
  have hs : n+(i+1)=i+n+1 := by omega
  have hr := ratio_eq_scaled (f := f) (n := n) (j := i+1) (c := c)
    (by omega) (by dsimp [c]; omega) (by rw [hs]; dsimp [c]; omega)
  rw [hs,show i+n+1-1=i+n by omega] at hr
  rw [hr] at hz0 hz1
  let e := C-(i+1)
  have hpow : (2:ℝ)^C=(2:ℝ)^e*(2:ℝ)^(i+1) := by
    rw [← pow_add,show e+(i+1)=C by dsimp [e]; omega]
  have heq :
      (2:ℝ)^C*(dd n:ℝ)*term (i+n) (f (i+n+1))-(((2:ℤ)^e*z:ℤ):ℝ) =
       (2:ℝ)^e*((2:ℝ)^(i+1)*(dd n:ℝ)*term (i+n) (f (i+n+1))-z) := by
    rw [hpow]
    push_cast
    ring
  refine ⟨(2:ℤ)^e*z, ?_, ?_⟩
  · rw [heq]
    exact mul_nonneg (by positivity) hz0
  · rw [heq]
    apply (mul_le_mul_of_nonneg_left hz1 (by positivity)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

private theorem geometric_value (n : ℕ) :
    (∑' i : ℕ, (1/(4*(n:ℝ)+2))^(i+1)) = 1/(4*(n:ℝ)+1) := by
  have hd : (1:ℝ) < 4*(n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : 1/(4*(n:ℝ)+2) < 1 := (div_lt_one (by positivity)).mpr hd
  have he : 1-1/(4*(n:ℝ)+2) = (4*(n:ℝ)+1)/(4*(n:ℝ)+2) := by
    field_simp
    ring
  simp_rw [pow_succ']
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) hr,he]
  field_simp

/-- A positive integer obstruction on arbitrarily late windows. -/
theorem irrational_of_recurrent_windows (f : ℕ → ℕ)
    (hbounds : ∀ᶠ k in atTop, f k ≤ k ∧ k ≤ 2*f k)
    (hwindows : ∃ᶠ n in atTop, ∃ C : ℕ, C ≤ n ∧
      (∀ k, n < k → k ≤ 2*n → k ≤ f k+C) ∧
      (2:ℝ)^C*((C:ℝ)^2*(5*(C:ℝ)+2)^C+3) < 2*(n:ℝ)+1) :
    Irrational (Erdos270.series f) := by
  rintro ⟨q,hq⟩
  let t := fun i : ℕ => term i (f (i+1))
  have hqt : (q:ℝ) = ∑' i, t i := hq.trans (by
    unfold Erdos270.series t term
    simp only [P_eq_prod,Nat.cast_prod])
  obtain ⟨K,hK⟩ := eventually_atTop.mp hbounds
  have tpos (i : ℕ) : 0 < t i := inv_pos.mpr (by exact_mod_cast ppos i (f (i+1)))
  have hsum : Summable t := by
    apply (summable_nat_add_iff (K+4)).mp
    have ht := (constant_tail (K+4) 0).summable
    apply ht.of_nonneg_of_le (fun i => (tpos _).le)
    intro i
    apply (anti _).antitone
    have h := (hK (i+(K+4)+1) (by omega)).2
    omega
  let A := q.den * ∏ i ∈ range K, P i (f (i+1))
  have hA : 0 < A := Nat.mul_pos q.den_pos (prod_pos fun i _ => ppos _ _)
  obtain ⟨n,hn,C,hCn,hlocal,hnM⟩ := frequently_atTop.mp hwindows (K+A+4)
  let M : ℝ := (2:ℝ)^C*((C:ℝ)^2*(5*(C:ℝ)+2)^C+3)
  have hnK : K ≤ n := by omega
  have hnA : A ≤ n := by omega
  change M < 2*(n:ℝ)+1 at hnM
  have hAd : A ∣ dd n := fixed_dvd_dd hA hnA
  have hP (i : ℕ) (hi : i<n) : P i (f (i+1)) ∣ dd n := by
    by_cases he : i<K
    · exact ((dvd_prod_of_mem (fun x => P x (f (x+1))) (mem_range.mpr he)).trans
        (dvd_mul_left _ _)).trans hAd
    · have ht : f (i+1) ≤ i+1 := (hK _ (by omega)).1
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
  have hD : (dd n:ℝ) = q.den*u := by exact_mod_cast hu
  push_cast at hrat
  have hInt : (dd n:ℝ)*∑' i, t (i+n) = ((u*q.num-v:ℤ):ℝ) := by
    push_cast
    linear_combination hpre + (q:ℝ)*hD + (u:ℝ)*hrat
  let X := (2:ℝ)^C*(dd n:ℝ)
  have hX : 0 < X := mul_pos (by positivity) (by exact_mod_cast dd_pos n)
  have hpoints (i : ℕ) (hi : i<C) :=
    coefficient_gap C n f i hi ⟨(hK (i+n+1) (by omega)).1, hlocal _ (by omega) (by omega)⟩
  choose z hz using hpoints
  let zval (i : ℕ) : ℤ := if hi : i<C then z i hi else 0
  let headError := ∑ i ∈ range C, (X*t (i+n)-(zval i:ℝ))
  have headLo : 0 ≤ headError := by
    apply sum_nonneg
    intro i hi
    simpa [zval,mem_range.mp hi] using (hz i (mem_range.mp hi)).1
  have headHi : headError ≤ (2:ℝ)^C*((C:ℝ)^2*(5*(C:ℝ)+2)^C)/(2*(n:ℝ)+1) := by
    have h := sum_le_sum (s := range C) fun i hi => (show X*t (i+n)-(zval i:ℝ) ≤
         (2:ℝ)^C*((C:ℝ)*(5*(C:ℝ)+2)^C/(2*(n:ℝ)+1)) by
      simpa [zval,mem_range.mp hi] using (hz i (mem_range.mp hi)).2)
    simp only [sum_const,card_range,nsmul_eq_mul] at h
    exact h.trans_eq (by ring)
  let geom := fun i : ℕ => (2:ℝ)^C*(1/(4*(n:ℝ)+2))^(i+1)
  have hgeoBase : Summable (fun i : ℕ => (1/(4*(n:ℝ)+2))^(i+1)) := by
    apply (summable_nat_add_iff 1).mpr
    exact summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hgeo : Summable geom := hgeoBase.mul_left _
  have hgeoValue : (∑' i, geom i) = (2:ℝ)^C/(4*(n:ℝ)+1) := by
    unfold geom
    rw [tsum_mul_left,geometric_value]
    ring
  have scaled_order (j i : ℕ) (hi : n+i+1 ≤ j+1) (hf' : n+i+1 ≤ f (j+1)) :
      X*t j ≤ geom i := by
    have hl : dd (n+i+1) ≤ P j (f (j+1)) := dd_le_order hi hf'
    have hle : t j ≤ tt (n+i) := by
      unfold t term tt
      exact inv_anti₀ (by exact_mod_cast dd_pos _) (by exact_mod_cast hl)
    have ht' : (dd n:ℝ)*tt (n+i) ≤ (1/(4*(n:ℝ)+2))^(i+1) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        tt_bd n i (4*n+2) (by omega) le_rfl
    unfold X geom
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans ht') (by positivity)
  let nearError := ∑ i ∈ range (n-C), X*t (i+C+n)
  have nearLo : 0 ≤ nearError := sum_nonneg fun i _ => (mul_pos hX (tpos _)).le
  have nearHi : nearError ≤ (2:ℝ)^C/(4*(n:ℝ)+1) := by
    have hs : nearError ≤ ∑ i ∈ range (n-C), geom i := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      apply scaled_order _ _ (by omega)
      have hk := hlocal (i+C+n+1) (by omega) (by omega)
      omega
    exact hs.trans ((hgeo.sum_le_tsum _ (fun i _ => by unfold geom; positivity)).trans_eq hgeoValue)
  let far := fun i => X*t (i+2*n)
  have farSum : Summable far := ((summable_nat_add_iff (2*n)).mpr hsum).mul_left X
  have farLo : 0 < ∑' i, far i :=
    farSum.tsum_pos (fun i => (mul_pos hX (tpos _)).le) 0 (mul_pos hX (tpos _))
  have farTerm (i e : ℕ) (he : e ≤ 1) : far (2*i+e) ≤ geom i := by
    apply scaled_order _ _ (by omega)
    have hk := (hK (2*i+e+2*n+1) (by omega)).2
    omega
  have farHi : (∑' i, far i) ≤ 2*((2:ℝ)^C/(4*(n:ℝ)+1)) := by
    have he : Summable (fun i : ℕ => far (2*i)) :=
      farSum.comp_injective (i := fun i => 2*i) (by intro j k h; change 2*j=2*k at h; omega)
    have ho : Summable (fun i : ℕ => far (2*i+1)) :=
      farSum.comp_injective (i := fun i => 2*i+1) (by intro j k h; change 2*j+1=2*k+1 at h; omega)
    rw [← tsum_even_add_odd he ho]
    have he' := he.tsum_le_tsum (fun i => by simpa using farTerm i 0 (by decide)) hgeo
    have ho' := ho.tsum_le_tsum (fun i => farTerm i 1 (by decide)) hgeo
    rw [hgeoValue] at he' ho'
    linarith
  have hsplit := (((summable_nat_add_iff n).mpr hsum).mul_left X).sum_add_tsum_nat_add C
  change (∑ i ∈ range C, X*t (i+n)) + (∑' i, X*t (i+C+n)) = ∑' i, X*t (i+n) at hsplit
  have hNearFar : nearError + (∑' i, far i) = ∑' i, X*t (i+C+n) := by
    have h := (((summable_nat_add_iff (C+n)).mpr hsum).mul_left X).sum_add_tsum_nat_add (n-C)
    have hv (i : ℕ) : i+(n-C)+(C+n)=i+2*n := by omega
    simpa only [nearError,far,← Nat.add_assoc,hv] using h
  rw [← hNearFar] at hsplit
  have htarget : X*(∑' i, t (i+n)) = (((2:ℤ)^C*(u*q.num-v):ℤ):ℝ) := by
    dsimp [X]
    rw [mul_assoc,hInt]
    push_cast
    ring
  have htsum : (∑' i, X*t (i+n)) = (((2:ℤ)^C*(u*q.num-v):ℤ):ℝ) := by
    rw [tsum_mul_left,htarget]
  rw [htsum] at hsplit
  let a : ℤ := (2:ℤ)^C*(u*q.num-v) - ∑ i ∈ range C, zval i
  have ha : (a:ℝ) = headError + nearError + ∑' i, far i := by
    dsimp [a,headError]
    push_cast at hsplit ⊢
    rw [sum_sub_distrib]
    linear_combination -hsplit
  have hlo : (0:ℝ) < a := by rw [ha]; linarith
  have hh : (a:ℝ) ≤ M/(2*(n:ℝ)+1) := by
    rw [ha]
    have ht' : (2:ℝ)^C/(4*(n:ℝ)+1) ≤ (2:ℝ)^C/(2*(n:ℝ)+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu := add_le_add (add_le_add headHi (nearHi.trans ht'))
      (farHi.trans (mul_le_mul_of_nonneg_left ht' (by norm_num)))
    refine hu.trans_eq ?_
    dsimp [M]
    ring
  have hhi : (a:ℝ) < 1 := hh.trans_lt ((div_lt_one (by positivity)).mpr hnM)
  have h₁ : 0<a := by exact_mod_cast hlo
  have h₂ : a<1 := by exact_mod_cast hhi
  omega

/-- The series is irrational for any eventual bounded nonnegative deficit.
The order need not be monotone. -/
theorem irrational_of_eventually_bounded_deficit (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ᶠ k in atTop, f k ≤ k ∧ k ≤ f k+C) : Irrational (Erdos270.series f) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hf
  apply irrational_of_recurrent_windows f
  · refine eventually_atTop.mpr ⟨K+2*C,?_⟩
    intro k hk
    have hb := hK k (by omega)
    exact ⟨hb.1,by omega⟩
  · apply frequently_atTop.mpr
    intro k
    let M : ℝ := (2:ℝ)^C*((C:ℝ)^2*(5*(C:ℝ)+2)^C+3)
    obtain ⟨r,hr⟩ := exists_nat_gt M
    let n := k+K+C+r
    refine ⟨n,by dsimp [n]; omega,C,by dsimp [n]; omega,?_,?_⟩
    · intro j hj _
      exact (hK j (by dsimp [n] at hj; omega)).2
    · have hnr : (r:ℝ) ≤ n := by exact_mod_cast (show r≤n by dsimp [n]; omega)
      change M < _
      linarith [Nat.cast_nonneg (α := ℝ) n]

end Erdos270BoundedGap

#print axioms Erdos270BoundedGap.irrational_of_recurrent_windows
#print axioms Erdos270BoundedGap.irrational_of_eventually_bounded_deficit
