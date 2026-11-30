import Recurrent
import OffsetRatios

/-! Rising factorial and offset identities for the scaled tail terms. -/

namespace Erdos270Scaled

open Finset Plateau270 Erdos270Records Erdos270Offsets

theorem asc_length_dvd (a k l : ℕ) (h : k ≤ l) :
    a.ascFactorial k ∣ a.ascFactorial l := by
  refine ⟨(a+k).ascFactorial (l-k), ?_⟩
  rw [Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le h]

theorem dd_asc (n : ℕ) : dd n = (n+1).ascFactorial n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
  rw [dd_fac, Nat.factorial_mul_ascFactorial]

private theorem odd_prod (n j : ℕ) :
    (∏ d ∈ bottomOffsets j, offsetValue n d) =
      ∏ i ∈ range j, (2*(n:ℝ)+2*(i:ℝ)+1) := by
  rw [bottomOffsets,prod_image]
  · apply prod_congr rfl
    intro i _
    simp [offsetValue]
    ring
  · intro a ha b hb he
    change 2*(a:ℤ)+1 = 2*(b:ℤ)+1 at he
    omega

private theorem dd_lift (n j : ℕ) :
    (dd (n+j):ℝ) = (dd n:ℝ)*(2:ℝ)^j * ∏ d ∈ bottomOffsets j, offsetValue n d := by
  simp only [odd_prod]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n+(j+1)=n+j+1 by omega,dd_succ,Nat.cast_mul,ih,prod_range_succ,pow_succ]
    push_cast
    ring

private theorem int_Icc_prod (a b : ℕ) :
    (∏ i ∈ Icc (a:ℤ) (b:ℤ), (i:ℝ)) = ∏ i ∈ Icc a b, (i:ℝ) := by
  symm
  refine prod_bij (fun i _ => (i:ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    have ⟨hl,hr⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩
  · intro i hi j hj he
    exact_mod_cast he
  · intro i hi
    have ⟨hl,hr⟩ := mem_Icc.mp hi
    have hi0 : 0 ≤ i := (Int.natCast_nonneg a).trans hl
    refine ⟨i.toNat, mem_Icc.mpr ⟨?_,?_⟩, Int.toNat_of_nonneg hi0⟩
    · exact_mod_cast (show (a:ℤ) ≤ (i.toNat:ℤ) by rwa [Int.toNat_of_nonneg hi0])
    · exact_mod_cast (show (i.toNat:ℤ) ≤ (b:ℤ) by rwa [Int.toNat_of_nonneg hi0])
  · intro i hi
    norm_cast

private theorem top_prod (n j c : ℕ) (h : c ≤ n+j) (hj : 1 ≤ n+j) :
    (∏ d ∈ topOffsets j c, offsetValue n d) =
      ((((2*(n+j)-c)+1).ascFactorial c : ℕ):ℝ) := by
  let a := 2*(n+j)-c
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hhi : a+c=2*(n+j) := by dsimp [a]; omega
  have hstart : startOffset j c+2*(n:ℤ) = ((a+1:ℕ):ℤ) := by
    push_cast
    dsimp [startOffset,a]
    omega
  have hend : 2*(j:ℤ)+1+2*(n:ℤ) = ((a+c:ℕ):ℤ)+1 := by rw [hhi]; push_cast; ring
  have hshift :
      (∏ d ∈ Ico (startOffset j c) (2*(j:ℤ)+1), offsetValue n d) =
        ∏ d ∈ Ico (startOffset j c+2*(n:ℤ)) (2*(j:ℤ)+1+2*(n:ℤ)), (d:ℝ) := by
    have he := prod_Ico_add' (fun d : ℤ => (d:ℝ)) (startOffset j c) (2*(j:ℤ)+1) (2*(n:ℤ))
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at he
    simpa only [offsetValue,add_comm] using he
  rw [topOffsets, ← Ico_add_one_right_eq_Icc, hshift,hstart,hend,Ico_add_one_right_eq_Icc,int_Icc_prod]
  have hP : P (a-1) c = (a+1).ascFactorial c := by unfold P; congr 1; omega
  have hQ := P_eq_prod (a-1) c
  rw [hP, show a-1+2=a+1 by omega, show a-1+1+c=a+c by omega] at hQ
  rw [hQ,Nat.cast_prod]

/-- A scaled term with fixed deficit is the rational function of the offsets. -/
theorem ratio_eq_scaled {f : ℕ → ℕ} {n j c : ℕ} (hj : 0 < j) (hc : c ≤ n+j)
    (hf : f (n+j)=n+j-c) :
    ratio n j c = (2:ℝ)^j*(dd n:ℝ)*term (n+j-1) (f (n+j)) := by
  let k := n+j
  have hk : 0 < k := by dsimp [k]; omega
  have hf' : k+f k=2*k-c := by dsimp [k]; omega
  have he : P (k-1) (f k) * ((2*k-c)+1).ascFactorial c = dd k := by
    unfold P
    rw [show k-1+2=k+1 by omega, ← hf', show k+f k+1=k+1+f k by omega,
      Nat.ascFactorial_mul_ascFactorial, show f k+c=k by dsimp [k]; omega, dd_asc]
  have hD : (0:ℝ) < dd n := by exact_mod_cast dd_pos n
  have hP : (0:ℝ) < P (k-1) (f k) := by exact_mod_cast ppos (k-1) (f k)
  have hB : 0 < ∏ d ∈ bottomOffsets j, offsetValue n d := by
    rw [odd_prod]
    exact prod_pos fun i _ => by positivity
  rw [ratio,top_prod n j c hc (by omega),term]
  have h1 : (P (k-1) (f k):ℝ) * (((2*k-c)+1).ascFactorial c : ℝ) = (dd k:ℝ) := by exact_mod_cast he
  have h2 : (dd k:ℝ) = (dd n:ℝ)*(2:ℝ)^j*∏ d ∈ bottomOffsets j, offsetValue n d := dd_lift n j
  change ((((2*k-c)+1).ascFactorial c : ℕ):ℝ)/(∏ d ∈ bottomOffsets j, offsetValue n d) =
    (2:ℝ)^j*(dd n:ℝ)*(P (k-1) (f k):ℝ)⁻¹
  field_simp [hP.ne',hB.ne']
  linear_combination h1+h2

/-- Clear a power of two and bound the remaining rational error on the positive side. -/
theorem scaled_polynomial_error_by_degree (C B degree n : ℕ) (f : ℕ → ℕ) (i : ℕ)
    (hi : i < C) (hiB : i < B)
    (hf : f (i+n+1) ≤ i+n+1 ∧ i+n+1 ≤ f (i+n+1)+B)
    (hdegree : (topOffsets (i+1) (i+n+1-f (i+n+1)) \ bottomOffsets (i+1)).card ≤ degree) :
    ∃ z : ℤ, 0 ≤ (2:ℝ)^C*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ∧
      (2:ℝ)^C*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ≤
        (2:ℝ)^C * ((B:ℝ)*(5*(B:ℝ)+2)^degree/(2*(n:ℝ)+1)) := by
  let c := i+n+1-f (i+n+1)
  obtain ⟨z,hz0,hz1⟩ := bounded_error_by_degree (n := n) (j := i+1) (c := c) (bound := B)
    (by omega) (by dsimp [c]; omega) hdegree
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

/-- Use the deficit as a bound on the number of unmatched numerator offsets. -/
theorem scaled_polynomial_error (C B n : ℕ) (f : ℕ → ℕ) (i : ℕ)
    (hi : i < C) (hiB : i < B)
    (hf : f (i+n+1) ≤ i+n+1 ∧ i+n+1 ≤ f (i+n+1)+B) :
    ∃ z : ℤ, 0 ≤ (2:ℝ)^C*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ∧
      (2:ℝ)^C*(dd n:ℝ)*term (i+n) (f (i+n+1))-z ≤
        (2:ℝ)^C * ((B:ℝ)*(5*(B:ℝ)+2)^B/(2*(n:ℝ)+1)) :=
  scaled_polynomial_error_by_degree C B B n f i hi hiB hf
    ((card_le_card sdiff_subset).trans ((top_cardinality _ _).le.trans (by omega)))

end Erdos270Scaled

#print axioms Erdos270Scaled.ratio_eq_scaled
