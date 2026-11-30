import LuckyBounded

/-! Exact translations of finite lucky-sieve stages. -/

namespace LuckyBounded

open OMA.S_oeis_a000959

def stageDenominator : ℕ → ℕ
  | 0 => 1
  | k+1 => (s k (k+1)-1)*stageDenominator k

def stageNumerator : ℕ → ℕ
  | 0 => 1
  | k+1 => s k (k+1)*stageNumerator k

private theorem extend_translation (k D E g : ℕ) (hgD : g ∣ D) (hgL : g ∣ s k (k+1))
    (prev : ∀ i t : ℕ, s k (i+t*D) = s k i+2*t*E) (i t : ℕ) :
    s (k+1) (i+t*((s k (k+1)-1)*(D/g))) =
      s (k+1) i+2*t*((s k (k+1)/g)*E) := by
  let L := s k (k+1)
  let d := L-1
  have hL : 1 < L := by have h := lower_stage k (k+1); omega
  have hd : 0 < d := by dsimp [d]; omega
  have flip : (D/g)*L = (L/g)*D := by
    calc
      _ = (D/g)*((L/g)*g) := by rw [Nat.div_mul_cancel hgL]
      _ = (L/g)*((D/g)*g) := by ring
      _ = _ := by rw [Nat.div_mul_cancel hgD]
  rw [s, s]
  change s k (i+t*(d*(D/g))+(i+t*(d*(D/g)))/d) =
    s k (i+i/d)+2*t*((L/g)*E)
  have he : t*(d*(D/g)) = d*(t*(D/g)) := by ring
  rw [he, Nat.add_mul_div_left _ _ hd]
  have hf : i+d*(t*(D/g))+(i/d+t*(D/g)) =
      (i+i/d)+(t*(L/g))*D := by
    calc
      _ = (i+i/d)+(t*(D/g))*(d+1) := by ring
      _ = _ := by
        rw [show d+1=L by dsimp [d]; omega, mul_assoc t, flip, ← mul_assoc t]
  rw [hf, prev]
  ring

/-- A product of inverse-stride periods translates every final position by the same amount. -/
theorem stage_translate (k i t : ℕ) :
    s k (i+t*stageDenominator k) = s k i+2*t*stageNumerator k := by
  induction k generalizing i t with
  | zero => simp [stageDenominator, stageNumerator, s]; ring
  | succ k ih =>
    simpa only [stageDenominator, stageNumerator, Nat.div_one] using
      extend_translation k (stageDenominator k) (stageNumerator k) 1
        (one_dvd _) (one_dvd _) ih i t

/-- Divide out the common factor of the previous period and the new odd stride. -/
def reducedDenominator : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let L := s k (k+1)
    let D := reducedDenominator k
    (L-1)*(D/Nat.gcd L D)

def reducedNumerator : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let L := s k (k+1)
    (L/Nat.gcd L (reducedDenominator k))*reducedNumerator k

theorem reduced_translate (k i t : ℕ) :
    s k (i+t*reducedDenominator k) = s k i+2*t*reducedNumerator k := by
  induction k generalizing i t with
  | zero => simp [reducedDenominator, reducedNumerator, s]; ring
  | succ k ih =>
    exact extend_translation k (reducedDenominator k) (reducedNumerator k)
      (Nat.gcd (s k (k+1)) (reducedDenominator k))
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) ih i t

theorem reducedNumerator_odd (k : ℕ) : Odd (reducedNumerator k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let L := s k (k+1)
    let g := Nat.gcd L (reducedDenominator k)
    have hd : g ∣ L := Nat.gcd_dvd_left _ _
    have hodd : Odd L := Nat.odd_iff.mpr (OMA.R_oeis_a000959_R1.sieve_odd k (k+1))
    have hdiv : Odd ((L/g)*g) := by rw [Nat.div_mul_cancel hd]; exact hodd
    exact (Nat.odd_mul.mp hdiv).1.mul ih

theorem reduced_antiperiod (k i : ℕ) :
    s k (i+reducedDenominator k)%4 = (s k i+2)%4 := by
  have h := reduced_translate k i 1
  rw [one_mul, mul_one] at h
  rw [h]
  have ho := Nat.odd_iff.mp (reducedNumerator_odd k)
  omega

theorem three_stage_translation (i : ℕ) : s 3 (i+32) = s 3 i+126 := by
  have h := reduced_translate 3 i 1
  simpa only [show reducedDenominator 3 = 32 by decide,
    show reducedNumerator 3 = 63 by decide, one_mul, mul_one] using h

theorem numerator_odd (k : ℕ) : stageNumerator k%2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [stageNumerator, Nat.mul_mod, ih, OMA.R_oeis_a000959_R1.sieve_odd]

theorem dyadic_dvd_denominator (k : ℕ) : 2^k ∣ stageDenominator k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hdiv : 2 ∣ s k (k+1)-1 := Nat.dvd_of_mod_eq_zero (by
      have h := OMA.R_oeis_a000959_R1.sieve_odd k (k+1)
      omega)
    simpa only [stageDenominator, pow_succ'] using Nat.mul_dvd_mul hdiv ih

/-- An odd number of stage translations flips the two odd residue classes modulo four. -/
theorem stage_antiperiod (k i t : ℕ) (ht : t%2 = 1) :
    s k (i+t*stageDenominator k)%4 = (s k i+2)%4 := by
  rw [stage_translate]
  have hprod : (t*stageNumerator k)%2 = 1 := by
    rw [Nat.mul_mod, ht, numerator_odd]
  have he : 2*t*stageNumerator k%4 = 2 := by
    rw [mul_assoc, show (4 : ℕ) = 2*2 by decide, Nat.mul_mod_mul_left, hprod]
  rw [Nat.add_mod _ (2*t*stageNumerator k), he]
  omega

private theorem mismatch_of_antiperiod (value : ℕ → ℕ) (D i r : ℕ)
    (hanti : ∀ j, value (j+D)%4 = (value j+2)%4) (hd : r ∣ D) :
    ∃ j < D/r,
      value (i+(j+1)*r)%4 ≠ value (i+j*r)%4 := by
  by_contra! hm
  have ht (j : ℕ) (hj : j ≤ D/r) :
      value (i+j*r)%4 = value i%4 := by
    induction j with
    | zero => simp
    | succ j ih => exact (hm j (by omega)).trans (ih (by omega))
  have h := ht (D/r) le_rfl
  rw [Nat.div_mul_cancel hd] at h
  have hflip := hanti i
  omega

/-- Each progression with a stride dividing the stage antiperiod has a residue change. -/
theorem stage_mismatch (k i r : ℕ) (hd : r ∣ stageDenominator k) :
    ∃ j < stageDenominator k/r,
      s k (i+(j+1)*r)%4 ≠ s k (i+j*r)%4 :=
  mismatch_of_antiperiod (s k) _ i r (fun a => by
    simpa only [one_mul] using stage_antiperiod k a 1 (by decide)) hd

private theorem count_with_antiperiod (value : ℕ → ℕ) (D i r : ℕ)
    (hanti : ∀ j, value (j+D)%4 = (value j+2)%4) (hd : r ∣ D) :
    r ≤ ((Finset.range (D)).filter
      (fun j => value (i+j+r)%4 ≠ value (i+j)%4)).card := by
  let witness (a : ℕ) := (mismatch_of_antiperiod value D (i+a) r hanti hd).choose
  have hw (a : ℕ) := (mismatch_of_antiperiod value D (i+a) r hanti hd).choose_spec
  let f (a : ℕ) := a+witness a*r
  have hsub : (Finset.range r).image f ⊆ (Finset.range (D)).filter
      (fun j => value (i+j+r)%4 ≠ value (i+j)%4) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    have ha' := Finset.mem_range.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · calc
        f a < (witness a+1)*r := by
          dsimp [f]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        _ ≤ (D/r)*r :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (hw a).1)
        _ = _ := Nat.div_mul_cancel hd
    · simpa [f, witness, Nat.add_mul, Nat.add_assoc] using (hw a).2
  have hinj : Set.InjOn f (Finset.range r) := by
    intro a ha b hb he
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hmod (x : ℕ) (hx : x < r) : f x%r = x := by
      simp [f, Nat.add_mod, Nat.mod_eq_of_lt hx]
    simpa only [hmod a ha', hmod b hb'] using congrArg (·%r) he
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
  exact hc

/-- Every window of the antiperiod length has at least r changed residues
under translation by a divisor r of that length. -/
theorem mismatches_per_window (k i r : ℕ) (hd : r ∣ stageDenominator k) :
    r ≤ ((Finset.range (stageDenominator k)).filter
      (fun j => s k (i+j+r)%4 ≠ s k (i+j)%4)).card :=
  count_with_antiperiod (s k) _ i r (fun a => by
    simpa only [one_mul] using stage_antiperiod k a 1 (by decide)) hd

theorem reducedDenominator_le (k : ℕ) : reducedDenominator k ≤ stageDenominator k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans ih)

theorem dyadic_dvd_reduced (k : ℕ) : 2^k ∣ reducedDenominator k := by
  induction k with
  | zero => decide
  | succ k ih =>
    let L := s k (k+1)
    let D := reducedDenominator k
    let g := Nat.gcd L D
    have hl : g ∣ L := Nat.gcd_dvd_left _ _
    have hd : g ∣ D := Nat.gcd_dvd_right _ _
    have hL : Odd L := Nat.odd_iff.mpr (OMA.R_oeis_a000959_R1.sieve_odd k (k+1))
    have hodd : Odd ((L/g)*g) := by rw [Nat.div_mul_cancel hl]; exact hL
    have hcop : Nat.Coprime (2^k) g := ((Nat.odd_mul.mp hodd).2.coprime_two_left).pow_left _
    have hdiv : 2^k ∣ (D/g)*g := by rw [Nat.div_mul_cancel hd]; exact ih
    have hg := hcop.dvd_of_dvd_mul_right hdiv
    have heven : 2 ∣ L-1 := Nat.dvd_of_mod_eq_zero (by
      have ho := Nat.odd_iff.mp hL
      omega)
    change 2^(k+1) ∣ (L-1)*(D/g)
    rw [pow_succ']
    exact Nat.mul_dvd_mul heven hg

/-- At every finite stage k, a dyadic shift through 2^k has at least
one changed residue per residue class in every shorter-period window. -/
theorem dyadic_stage_mismatches (k i m : ℕ) (hm : m ≤ k) :
    2^m ≤ ((Finset.range (reducedDenominator k)).filter
      (fun j => s k (i+j+2^m)%4 ≠ s k (i+j)%4)).card :=
  count_with_antiperiod (s k) _ i (2^m) (reduced_antiperiod k)
    ((Nat.pow_dvd_pow _ hm).trans (dyadic_dvd_reduced k))

end LuckyBounded

#print axioms LuckyBounded.stage_translate
#print axioms LuckyBounded.dyadic_dvd_denominator
#print axioms LuckyBounded.stage_antiperiod
#print axioms LuckyBounded.stage_mismatch
#print axioms LuckyBounded.mismatches_per_window
#print axioms LuckyBounded.reduced_translate
#print axioms LuckyBounded.reduced_antiperiod
#print axioms LuckyBounded.three_stage_translation
#print axioms LuckyBounded.dyadic_stage_mismatches
