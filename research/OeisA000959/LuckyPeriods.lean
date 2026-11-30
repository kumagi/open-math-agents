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

/-- A product of inverse-stride periods translates every final position by the same amount. -/
theorem stage_translate (k i t : ℕ) :
    s k (i+t*stageDenominator k) = s k i+2*t*stageNumerator k := by
  induction k generalizing i t with
  | zero => simp [stageDenominator, stageNumerator, s]; ring
  | succ k ih =>
    let L := s k (k+1)
    let d := L-1
    have hL : 1 < L := by have h := lower_stage k (k+1); omega
    have hd : 0 < d := by dsimp [d]; omega
    rw [s, s]
    change s k (i+t*(d*stageDenominator k)+(i+t*(d*stageDenominator k))/d) =
      s k (i+i/d)+2*t*(L*stageNumerator k)
    have he : t*(d*stageDenominator k) = d*(t*stageDenominator k) := by ring
    rw [he, Nat.add_mul_div_left _ _ hd]
    have hf : i+d*(t*stageDenominator k)+(i/d+t*stageDenominator k) =
        (i+i/d)+(t*L)*stageDenominator k := by
      calc
        _ = (i+i/d)+(t*stageDenominator k)*(d+1) := by ring
        _ = _ := by rw [show d+1=L by dsimp [d]; omega]; ring
    rw [hf, ih]
    ring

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

/-- Each progression with a stride dividing the stage antiperiod has a residue change. -/
theorem stage_mismatch (k i r : ℕ) (hd : r ∣ stageDenominator k) :
    ∃ j < stageDenominator k/r,
      s k (i+(j+1)*r)%4 ≠ s k (i+j*r)%4 := by
  by_contra! hm
  have ht (j : ℕ) (hj : j ≤ stageDenominator k/r) :
      s k (i+j*r)%4 = s k i%4 := by
    induction j with
    | zero => simp
    | succ j ih => exact (hm j (by omega)).trans (ih (by omega))
  have h := ht (stageDenominator k/r) le_rfl
  rw [Nat.div_mul_cancel hd] at h
  have ht := stage_antiperiod k i 1 (by decide)
  rw [one_mul] at ht
  omega

/-- Every window of the antiperiod length has at least r changed residues
under translation by a positive divisor r of that length. -/
theorem mismatches_per_window (k i r : ℕ)
    (hd : r ∣ stageDenominator k) :
    r ≤ ((Finset.range (stageDenominator k)).filter
      (fun j => s k (i+j+r)%4 ≠ s k (i+j)%4)).card := by
  let witness (a : ℕ) := (stage_mismatch k (i+a) r hd).choose
  have hw (a : ℕ) := (stage_mismatch k (i+a) r hd).choose_spec
  let f (a : ℕ) := a+witness a*r
  have hsub : (Finset.range r).image f ⊆ (Finset.range (stageDenominator k)).filter
      (fun j => s k (i+j+r)%4 ≠ s k (i+j)%4) := by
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
        _ ≤ (stageDenominator k/r)*r :=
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

end LuckyBounded

#print axioms LuckyBounded.stage_translate
#print axioms LuckyBounded.dyadic_dvd_denominator
#print axioms LuckyBounded.stage_antiperiod
#print axioms LuckyBounded.stage_mismatch
#print axioms LuckyBounded.mismatches_per_window
