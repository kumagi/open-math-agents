import TernaryPeriods

/-! Counting all residue classes that survive any number of trailing ternary digits. -/

namespace A060318

open Finset
open scoped Classical

/-- No digit two among the indicated number of low ternary digits. -/
def good (digits n : ℕ) : Prop := ∀ i < digits, digit i n ≠ 2

/-- Admitted exponent classes for the lowest k+1 digits. -/
noncomputable def level (k : ℕ) : Finset ℕ :=
  (range (2*3^k)).filter (good (k+1))

private lemma digit_from_mod (k r j i : ℕ) (hi : i < k+1) :
    digit i (r+j*(2*3^k)) = digit i r := by
  have hdvd : (3 : ℕ)^(i+1) ∣ 3^(k+1) := Nat.pow_dvd_pow _ (by omega)
  have h := period_shift k r j
  have he :
      ((2 : ℕ)^(r+j*(2*3^k))-1) % 3^(i+1) =
        ((2 : ℕ)^r-1) % 3^(i+1) := by
    calc
      _ = (((2 : ℕ)^(r+j*(2*3^k))-1) % 3^(k+1)) % 3^(i+1) :=
        (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = _ := by rw [h, Nat.mod_mod_of_dvd _ hdvd]
  unfold digit
  rw [← Nat.mod_mul_right_div_self ((2 : ℕ)^(r+j*(2*3^k))-1) (3^i) 3,
      ← Nat.mod_mul_right_div_self ((2 : ℕ)^r-1) (3^i) 3]
  exact congrArg (fun n : ℕ => n / 3^i) (by simpa only [pow_succ] using he)

private noncomputable def lifts (k r : ℕ) : Finset ℕ :=
  ((range 3).filter (fun j => digit (k+1) (r+j*(2*3^k)) ≠ 2)).image
    (fun j => r+j*(2*3^k))

private lemma period_succ (k : ℕ) : 2*3^(k+1) = 3*(2*3^k) := by
  rw [pow_succ]
  ring

private lemma level_succ (k : ℕ) : level (k+1) = (level k).biUnion (lifts k) := by
  ext n
  constructor
  · intro hn
    have ⟨hnl,hng⟩ : n < 2*3^(k+1) ∧ good (k+2) n := by simpa [level] using hn
    let P : ℕ := 2*3^k
    let r := n%P
    let j := n/P
    have hP : 0 < P := by dsimp [P]; positivity
    have hr : r < P := Nat.mod_lt _ hP
    have hj : j < 3 := by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      exact (period_succ k) ▸ hnl
    have hnay : r+j*(2*3^k) = n := by
      simpa [r,j,P,Nat.mul_comm] using Nat.mod_add_div n P
    have hrg : good (k+1) r := by
      intro i hi
      rw [← digit_from_mod k r j i hi, hnay]
      exact hng i (by omega)
    apply mem_biUnion.mpr
    refine ⟨r, by simpa [level, P] using And.intro hr hrg, ?_⟩
    apply mem_image.mpr
    refine ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, ?_⟩, hnay⟩
    rw [hnay]
    exact hng _ (by omega)
  · intro hn
    obtain ⟨r, hr, hn⟩ := mem_biUnion.mp hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have ⟨hrl,hrg⟩ : r < 2*3^k ∧ good (k+1) r := by simpa [level] using hr
    have ⟨hjl,hjg⟩ : j < 3 ∧ digit (k+1) (r+j*(2*3^k)) ≠ 2 := by simpa using hj
    suffices r+j*(2*3^k) < 2*3^(k+1) ∧ good (k+2) (r+j*(2*3^k)) by simpa [level]
    constructor
    · rw [period_succ]
      have hm : j*(2*3^k) ≤ 2*(2*3^k) := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro i hi
      by_cases hl : i < k+1
      · rw [digit_from_mod k r j i hl]
        exact hrg i hl
      · obtain rfl : i = k+1 := by omega
        exact hjg

private lemma lifts_disjoint (k : ℕ) :
    (↑(level k) : Set ℕ).PairwiseDisjoint (lifts k) := by
  intro a ha b hb hne
  apply disjoint_left.mpr
  intro n h1 h2
  obtain ⟨j,_,hj⟩ := mem_image.mp h1
  obtain ⟨l,_,hl⟩ := mem_image.mp h2
  have ha' : a < 2*3^k := (mem_filter.mp ha).1 |> mem_range.mp
  have hb' : b < 2*3^k := (mem_filter.mp hb).1 |> mem_range.mp
  have hja : n%(2*3^k) = a := by
    rw [← hj]
    simp [Nat.add_mod, Nat.mod_eq_of_lt ha']
  have hlb : n%(2*3^k) = b := by
    rw [← hl]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hb']
  exact hne (hja.symm.trans hlb)

private lemma card_lifts (k r : ℕ) : (lifts k r).card = 2 := by
  unfold lifts
  rw [card_image_of_injective]
  · exact permitted_lifts k r
  · intro a b h
    have hp : 0 < 2*(3 : ℕ)^k := by positivity
    exact (Nat.mul_right_cancel_iff hp).mp (Nat.add_left_cancel h)

/-- Exactly 2^(k+1) classes survive the lowest k+1 digits in a period of length 2*3^k. -/
theorem card_level (k : ℕ) : (level k).card = 2^(k+1) := by
  induction k with
  | zero =>
    have he : level 0 = ({0,1} : Finset ℕ) := by
      ext n
      simp only [level, pow_zero, Nat.mul_one, mem_filter, mem_range,
        mem_insert, mem_singleton]
      constructor
      · intro h
        omega
      · rintro (rfl | rfl) <;> refine ⟨by omega, ?_⟩ <;> intro i hi <;> interval_cases i <;> decide
    rw [he]
    decide
  | succ k ih =>
    rw [level_succ, card_biUnion (lifts_disjoint k)]
    simp [card_lifts, ih, pow_succ]


/-- The lowest k+1 digits are admissible precisely when the exponent residue is. -/
theorem good_mod (k n : ℕ) : good (k+1) (n%(2*3^k)) ↔ good (k+1) n := by
  have h : n%(2*3^k)+(n/(2*3^k))*(2*3^k) = n := by
    simpa [Nat.mul_comm] using Nat.mod_add_div n (2*3^k)
  have hd (i : ℕ) (hi : i < k+1) :
      digit i n = digit i (n%(2*3^k)) := by
    exact (congrArg (digit i) h.symm).trans (digit_from_mod k _ (n/(2*3^k)) i hi)
  constructor <;> intro hg i hi
  · rw [hd i hi]
    exact hg i hi
  · rw [← hd i hi]
    exact hg i hi

/-- Uniform bound for the number of admissible exponents in any interval of length N. -/
theorem uniform_interval_count (M N k : ℕ) :
    ((range N).filter (fun i => good (k+1) (M+i))).card ≤ (N/(2*3^k)+1)*2^(k+1) := by
  let P : ℕ := 2*3^k
  let encode (n : ℕ) := (n/P,(M+n)%P)
  let selected := (range N).filter (fun i => good (k+1) (M+i))
  have hP : 0 < P := by dsimp [P]; positivity
  have henc : Function.Injective encode := by
    intro a b h
    have ha : a/P = b/P := congrArg Prod.fst h
    have hb : a%P = b%P := Nat.ModEq.add_left_cancel' M (congrArg Prod.snd h)
    have h1 := Nat.mod_add_div a P
    have h2 := Nat.mod_add_div b P
    rw [ha,hb] at h1
    exact h1.symm.trans h2
  have sub : selected.image encode ⊆ (range (N/P+1)) ×ˢ level k := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    have ⟨hlt,hgood⟩ : n < N ∧ good (k+1) (M+n) := by simpa [selected] using hn
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)), ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP), (good_mod k (M+n)).mpr hgood⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ henc, card_product, card_range, card_level] at h
  exact h

/-- Uniformly bound the number of admitted indices below any cutoff, including incomplete periods. -/
theorem uniform_count (N k : ℕ) :
    ((range N).filter (good (k+1))).card ≤ (N/(2*3^k)+1)*2^(k+1) := by
  simpa only [Nat.zero_add] using uniform_interval_count 0 N k

end A060318

#print axioms A060318.card_level
#print axioms A060318.uniform_count
#print axioms A060318.uniform_interval_count
