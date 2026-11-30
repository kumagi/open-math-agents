import ScaledTerms

/-! Irrationality with a bounded variable deficit for Erdős Problem 270. -/

namespace Erdos270BoundedGap

open Finset Filter Plateau270 Erdos270Records Erdos270Offsets Erdos270Scaled

private theorem dd_le_order {i C : ℕ} {f : ℕ → ℕ} (hC : C ≤ i+1)
    (hf : i+1 ≤ f (i+1)+C) : dd (i+1-C) ≤ P i (f (i+1)) := by
  rw [dd_asc]
  let j := i+1-C
  have hj : j ≤ f (i+1) := by dsimp [j]; omega
  exact (Nat.ascFactorial_le j (show j+1 ≤ i+2 by dsimp [j]; omega)).trans
    (Nat.le_of_dvd (ppos _ _) (asc_length_dvd (i+2) j (f (i+1)) hj))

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

/-- The series is irrational for any eventual bounded nonnegative deficit.
The order need not be monotone. -/
theorem irrational_of_eventually_bounded_deficit (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ᶠ k in atTop, f k ≤ k ∧ k ≤ f k+C) : Irrational (Erdos270.series f) := by
  rintro ⟨q,hq⟩
  let t := fun i : ℕ => term i (f (i+1))
  have hqt : (q:ℝ) = ∑' i, t i := hq.trans (by
    unfold Erdos270.series t term
    simp only [P_eq_prod,Nat.cast_prod])
  obtain ⟨K,hK⟩ := eventually_atTop.mp hf
  have tpos (i : ℕ) : 0 < t i := inv_pos.mpr (by exact_mod_cast ppos i (f (i+1)))
  have hsum : Summable t := by
    apply (summable_nat_add_iff (K+C+2)).mp
    have ht := (constant_tail (K+C+2) 0).summable
    apply ht.of_nonneg_of_le (fun i => (tpos _).le)
    intro i
    apply (anti _).antitone
    have h := (hK (i+(K+C+2)+1) (by omega)).2
    omega
  let A := q.den * ∏ i ∈ range K, P i (f (i+1))
  have hA : 0 < A := Nat.mul_pos q.den_pos (prod_pos fun i _ => ppos _ _)
  let M : ℝ := (2:ℝ)^C*((C:ℝ)^2*(5*(C:ℝ)+2)^C+1)
  obtain ⟨r,hr⟩ := exists_nat_gt M
  let n := K+A+r+C+1
  have hnK : K ≤ n := by dsimp [n]; omega
  have hnA : A ≤ n := by dsimp [n]; omega
  have hnM : M < 2*(n:ℝ)+1 := by
    have hnr : (r:ℝ) ≤ n := by exact_mod_cast (show r≤n by dsimp [n]; omega)
    linarith [show (0:ℝ) ≤ n by positivity]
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
  have hpoints (i : ℕ) (hi : i<C) := coefficient_gap C n f i hi (hK (i+n+1) (by omega))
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
  have tailTerm (i : ℕ) : (dd n:ℝ)*t (i+C+n) ≤ (1/(4*(n:ℝ)+2))^(i+1) := by
    have hl : dd (i+n+1) ≤ P (i+C+n) (f (i+C+n+1)) := by
      rw [show i+n+1=i+C+n+1-C by omega]
      exact dd_le_order (by omega) (hK _ (by omega)).2
    have hle : t (i+C+n) ≤ tt (n+i) := by
      unfold t term tt
      rw [show n+i+1=i+n+1 by omega]
      exact inv_anti₀ (by exact_mod_cast dd_pos _) (by exact_mod_cast hl)
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
      (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using tt_bd n i (4*n+2) (by omega) le_rfl)
  have hgeo : Summable (fun i : ℕ => (1/(4*(n:ℝ)+2))^(i+1)) := by
    apply (summable_nat_add_iff 1).mpr
    exact summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hTailSum : Summable (fun i => X*t (i+C+n)) :=
    (((summable_nat_add_iff (C+n)).mpr hsum).mul_left X).congr fun i => by rw [Nat.add_assoc]
  have tailLo : 0 < ∑' i, X*t (i+C+n) :=
    hTailSum.tsum_pos (fun i => (mul_pos hX (tpos _)).le) 0 (mul_pos hX (tpos _))
  have tailHi : (∑' i, X*t (i+C+n)) ≤ (2:ℝ)^C/(4*(n:ℝ)+1) := by
    have h := hTailSum.tsum_le_tsum (fun i => by
      dsimp [X]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tailTerm i) (by positivity)) (hgeo.mul_left _)
    simp only [tsum_mul_left,geometric_value] at h ⊢
    simpa [div_eq_mul_inv] using h
  have hsplit := (((summable_nat_add_iff n).mpr hsum).mul_left X).sum_add_tsum_nat_add C
  change (∑ i ∈ range C, X*t (i+n)) + (∑' i, X*t (i+C+n)) = ∑' i, X*t (i+n) at hsplit
  have htarget : X*(∑' i, t (i+n)) = (((2:ℤ)^C*(u*q.num-v):ℤ):ℝ) := by
    dsimp [X]
    rw [mul_assoc,hInt]
    push_cast
    ring
  have htsum : (∑' i, X*t (i+n)) = (((2:ℤ)^C*(u*q.num-v):ℤ):ℝ) := by
    rw [tsum_mul_left,htarget]
  rw [htsum] at hsplit
  let a : ℤ := (2:ℤ)^C*(u*q.num-v) - ∑ i ∈ range C, zval i
  have ha : (a:ℝ) = headError + ∑' i, X*t (i+C+n) := by
    dsimp [a,headError]
    push_cast at hsplit ⊢
    rw [sum_sub_distrib]
    linear_combination -hsplit
  have hlo : (0:ℝ) < a := by rw [ha]; linarith
  have hh : (a:ℝ) ≤ M/(2*(n:ℝ)+1) := by
    rw [ha]
    have ht' : (2:ℝ)^C/(4*(n:ℝ)+1) ≤ (2:ℝ)^C/(2*(n:ℝ)+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu := add_le_add headHi (tailHi.trans ht')
    refine hu.trans_eq ?_
    dsimp [M]
    ring
  have hhi : (a:ℝ) < 1 := hh.trans_lt ((div_lt_one (by positivity)).mpr hnM)
  have h₁ : 0<a := by exact_mod_cast hlo
  have h₂ : a<1 := by exact_mod_cast hhi
  omega

end Erdos270BoundedGap

#print axioms Erdos270BoundedGap.irrational_of_eventually_bounded_deficit
