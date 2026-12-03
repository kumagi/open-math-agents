import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
import Mathlib

namespace GoldbachOddTotients
open Finset

private def odds (t : ℕ) := (Icc 1 t).filter Odd
private def oddTerms (k : ℕ) : Finset ℕ := (range (k+1)).image (fun j => 2*j+1)

private lemma odd_terms (k : ℕ) : odds (2*k+1) = oddTerms k := by
  ext d
  simp only [odds, oddTerms, mem_filter, mem_Icc, mem_image, mem_range, Odd]
  constructor
  · rintro ⟨⟨h, h'⟩,j,hj⟩
    exact ⟨j,by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨by omega,by omega⟩,j,by omega⟩

private lemma harmonic_step (a : ℝ) (ha : 0 < a) :
    1/(a+2) ≤ (Real.log (a+2)-Real.log a)/2 := by
  have hb : 0 < a+2 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  have he : 1 - a/(a+2) = 2/(a+2) := by field_simp; ring
  rw [he] at h
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = 2 / (a+2) := by ring
    _ ≤ _ := h

private lemma odd_harmonic_at (k : ℕ) :
    (∑ d ∈ odds (2*k+1), (1 : ℝ)/d) ≤ 1 + Real.log (2*(k:ℝ)+1)/2 := by
  rw [odd_terms,oddTerms, sum_image]
  · induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      push_cast at *
      have h := harmonic_step (2*(k:ℝ)+1) (by positivity)
      have eq : 2*((k:ℝ)+1)+1 = 2*k+1+2 := by ring
      rw [eq]
      linarith
  · intro a ha b hb h
    change 2*a+1=2*b+1 at h
    omega

private lemma odd_harmonic (t : ℕ) (ht : 1 ≤ t) :
    (∑ d ∈ odds t, (1:ℝ)/d) ≤ 1 + Real.log t/2 := by
  let k := (t-1)/2
  have hkt : 2*k+1 ≤ t := by dsimp [k]; omega
  have hs : odds t = odds (2*k+1) := by
    ext d
    simp only [odds,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hd, hdt⟩, hodd⟩
      refine ⟨⟨hd, ?_⟩,hodd⟩
      obtain ⟨j,hj⟩ := hodd
      dsimp [k]
      omega
    · exact fun h => ⟨⟨h.1.1,h.1.2.trans hkt⟩,h.2⟩
  rw [hs]
  apply (odd_harmonic_at k).trans
  have hh : 2*(k:ℝ)+1 ≤ t := by exact_mod_cast hkt
  linarith [Real.log_le_log (by positivity) hh]

/-- Product over the selected prime divisors of n, divided by n. -/
private noncomputable def weighted (P : Finset ℕ) (n : ℕ) : ℝ :=
  (∏ p ∈ P, if p ∣ n then 1 + 1/((p:ℝ)-1) else 1) / n

private lemma weighted_nonneg {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    0 ≤ weighted P n := by
  apply div_nonneg _ (by positivity)
  apply prod_nonneg
  intro p h
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  split_ifs <;> positivity

private lemma weighted_mul {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {p : ℕ} (hp : p.Prime) (hnot : p ∉ P) (k : ℕ) :
    weighted P (p*k) = weighted P k / p := by
  have hprod : ∀ q ∈ P, (q ∣ p*k) ↔ q ∣ k := by
    intro q hq
    rw [(hP q hq).dvd_mul]
    have hnd : ¬q ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · exact (hP q hq).ne_one h
      · exact hnot (h ▸ hq)
    simp [hnd]
  unfold weighted
  rw [Nat.cast_mul, div_div, mul_comm (k:ℝ) (p:ℝ)]
  congr 1
  apply prod_congr rfl
  intro q hq
  simp only [hprod q hq]

private lemma weighted_insert {P : Finset ℕ} {p : ℕ} (hnot : p ∉ P) (n : ℕ) :
    weighted (insert p P) n = weighted P n +
      (if p ∣ n then weighted P n / ((p:ℝ)-1) else 0) := by
  unfold weighted
  rw [prod_insert hnot]
  split_ifs <;> ring

private lemma weighted_step (t : ℕ) {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {p : ℕ} (hp : p.Prime) (hnot : p ∉ P) :
    (∑ n ∈ odds t, weighted (insert p P) n) ≤
      (1 + 1/((p:ℝ)*(p-1))) * ∑ n ∈ odds t, weighted P n := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  let S := (odds t).filter (p ∣ ·)
  let K := S.image (fun d => d / p)
  have hKS : K ⊆ odds t := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    obtain ⟨hdo, hpd⟩ := mem_filter.mp hd
    obtain ⟨hdi, hodd⟩ := mem_filter.mp hdo
    have hh := Nat.mul_div_cancel' hpd
    have hdpos := (mem_Icc.mp hdi).1
    have hterm : Odd (p*(d/p)) := (congrArg Odd hh).mpr hodd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdpos hpd) hp.pos,
      (Nat.div_le_self ..).trans (mem_Icc.mp hdi).2⟩, (Nat.odd_mul.mp hterm).2⟩
  have hchange : (∑ d ∈ S, weighted P d) = (∑ k ∈ K, weighted P k) / p := by
    rw [sum_div, sum_image]
    · apply sum_congr rfl
      intro d hd
      have hpd := (mem_filter.mp hd).2
      conv_lhs => rw [← Nat.mul_div_cancel' hpd]
      exact weighted_mul hP hp hnot (d/p)
    · intro a ha b hb heq
      change a/p=b/p at heq
      have h1 := Nat.mul_div_cancel' (mem_filter.mp ha).2
      have h2 := Nat.mul_div_cancel' (mem_filter.mp hb).2
      rw [heq] at h1
      omega
  have hle := sum_le_sum_of_subset_of_nonneg hKS (fun k _ _ => weighted_nonneg hP k)
  simp_rw [weighted_insert hnot]
  rw [sum_add_distrib, ← sum_filter, ← sum_div]
  change _ + (∑ n ∈ S, weighted P n) / _ ≤ _
  rw [hchange]
  have hh := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle
    (Nat.cast_nonneg p)) (sub_nonneg.mpr hpR.le)
  calc
    _ ≤ _ := add_le_add_right hh _
    _ = _ := by rw [add_mul,one_mul,div_div]; ring

private def primes (k : ℕ) : Finset ℕ :=
  ((range k).image (fun i => 2*i+3)).filter Nat.Prime

private noncomputable def amp (k : ℕ) : ℝ := 3*((k:ℝ)+1)/(2*k+3)

private lemma amp_step (k : ℕ) :
    (1+1/((2*(k:ℝ)+3)*(2*k+2)))*amp k ≤ amp (k+1) := by
  unfold amp
  push_cast
  have hk : 0 ≤ (k:ℝ) := by positivity
  field_simp
  nlinarith [sq_nonneg (k:ℝ), pow_nonneg hk 3, pow_nonneg hk 4]

private lemma amp_pos (k : ℕ) : 0 < amp k := by unfold amp; positivity

private lemma total_bound (k t : ℕ) :
    (∑ n ∈ odds t, weighted (primes k) n) ≤ amp k * ∑ n ∈ odds t, (1:ℝ)/n := by
  induction k with
  | zero => simp [primes,weighted,amp]
  | succ k ih =>
    let p := 2*k+3
    let c : ℝ := 1+1/((p:ℝ)*(p-1))
    have hp1 : (1:ℝ)<p := by dsimp [p]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc : 1 ≤ c := by dsimp [c]; exact le_add_of_nonneg_right (by positivity)
    have hnot : p ∉ primes k := by
      intro h
      obtain ⟨j,hj,hval⟩ := mem_image.mp (mem_filter.mp h).1
      have := mem_range.mp hj
      change 2*j+3 = 2*k+3 at hval
      omega
    have hnext : primes (k+1) = if p.Prime then insert p (primes k) else primes k := by
      simp [primes,range_add_one,image_insert,filter_insert,p]
    have h1 : (∑ n ∈ odds t, weighted (primes (k+1)) n) ≤
        c * ∑ n ∈ odds t, weighted (primes k) n := by
      rw [hnext]
      split_ifs with hp
      · exact weighted_step t (fun q hq => (mem_filter.mp hq).2) hp hnot
      · apply le_mul_of_one_le_left _ hc
        exact sum_nonneg (fun n _ => weighted_nonneg (fun q hq => (mem_filter.mp hq).2) n)
    have h2 : c * amp k ≤ amp (k+1) := by
      convert amp_step k using 1
      dsimp [c,p]
      push_cast
      ring_nf
    calc
      _ ≤ _ := h1
      _ ≤ c * (amp k * ∑ n ∈ odds t, (1:ℝ)/n) := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (sum_nonneg (by intros; positivity))

private lemma weighted_full {d t : ℕ} (hd : d ∈ odds t) :
    weighted (primes t) d = (1:ℝ)/d.totient := by
  obtain ⟨hi, hodd⟩ := mem_filter.mp hd
  obtain ⟨hd1,hdt⟩ := mem_Icc.mp hi
  have hset : (primes t).filter (· ∣ d) = d.primeFactors := by
    ext q
    simp only [primes,mem_filter,Nat.mem_primeFactors,mem_image,mem_range]
    constructor
    · rintro ⟨⟨_, hp⟩,hdiv⟩
      exact ⟨hp,hdiv,by omega⟩
    · rintro ⟨hp,hdiv,hd0⟩
      obtain ⟨j,hj⟩ := hodd.of_dvd_nat hdiv
      have hqt := (Nat.le_of_dvd hd1 hdiv).trans hdt
      have hq := hp.two_le
      exact ⟨⟨⟨j-1,by omega,by omega⟩,hp⟩,hdiv⟩
  have hphi := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at hphi
  have heuler : (∏ p ∈ d.primeFactors, (1+1/((p:ℝ)-1))) =
      (∏ p ∈ d.primeFactors, (1-(p:ℝ)⁻¹))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro q hq
    have hq1 : (1:ℝ)<q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
    have hq0 : (q:ℝ) ≠ 0 := by linarith
    have hq2 : (q:ℝ)-1 ≠ 0 := by linarith
    have hr : 1-(q:ℝ)⁻¹ = ((q:ℝ)-1)/q := by field_simp
    rw [hr, inv_div]
    field_simp
    ring
  unfold weighted
  rw [← prod_filter, hset, heuler, hphi]
  simp [div_eq_mul_inv,mul_comm]

theorem sum_odd_inverse_totients (t : ℕ) (ht : 1 ≤ t) :
    (∑ d ∈ (Icc 1 t).filter Odd, (1:ℝ)/d.totient) ≤ (3/2)*(1+Real.log t/2) := by
  change (∑ d ∈ odds t, _) ≤ _
  have hh := odd_harmonic t ht
  have ha : amp t ≤ 3/2 := by
    unfold amp
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc
    _ = ∑ d ∈ odds t, weighted (primes t) d := sum_congr rfl (fun d hd => (weighted_full hd).symm)
    _ ≤ _ := total_bound t t
    _ ≤ _ := mul_le_mul ha hh (sum_nonneg (by intros; positivity)) (by norm_num)

end GoldbachOddTotients

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1.H3 := GoldbachOddTotients.sum_odd_inverse_totients
