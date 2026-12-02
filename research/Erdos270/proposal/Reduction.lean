import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1
import Mathlib

/-! An integer-only finite certificate excludes a proposed denominator.
H1 gives the independent jump obstruction of the rational case.
H2 asks for a finite witness for each candidate denominator among the
remaining orders. Its statement uses no real series, logarithm or irrationality.
A strict gap is necessary because the tail is positive even when the prefix
is an integer. -/

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1
open Filter Finset

def H1 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
  ¬ Irrational (Erdos270.series f) → (∀ᶠ n in atTop, (n+f n).choose (f n) * (n+f n+2)^(f (n+1)-f n-1) ≤ Nat.lcmUpto (n+f n))

def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
  (∀ᶠ n in atTop, f n ≤ n) → (∀ᶠ n in atTop, (n+f n).choose (f n) * (n+f n+2)^(f (n+1)-f n-1) ≤ Nat.lcmUpto (n+f n)) →
  ∀ q : ℕ, 0 < q → ∃ n : ℕ,
    let D := (f n).factorial * Nat.lcmUpto (n+f n)
    let A := ∑ i ∈ Finset.range n, D / (i+2).ascFactorial (f (i+1))
    let r := f (n+1)
    2 ≤ r ∧ q*D < (D - (q*A)%D) * ((r-1)*(n+2).ascFactorial (r-1))

def H3 : Prop := ∀ f : ℕ → ℕ, Monotone f → ∀ q n : ℕ, 0 < q →
  (let D := (f n).factorial * Nat.lcmUpto (n+f n)
    let A := ∑ i ∈ Finset.range n, D / (i+2).ascFactorial (f (i+1))
    let r := f (n+1)
    2 ≤ r ∧ q*D < (D - (q*A)%D) * ((r-1)*(n+2).ascFactorial (r-1))) →
  ∀ z : ℤ, (q:ℝ)*Erdos270.series f ≠ z

theorem main : H1 → H2 → H3 → OMA.R_Erdos270_erdos_270_variants_monotone_R1.H1 := by
  intro hj hw hex f hf ht hu
  by_contra hrat
  obtain ⟨r,hr⟩ := not_not.mp hrat
  obtain ⟨n,hn⟩ := hw f hf ht hu (hj f hf ht hrat) r.den (Rat.den_pos r)
  apply hex f hf r.den n (Rat.den_pos r) hn r.num
  rw [← hr,mul_comm]
  exact_mod_cast Rat.mul_den_eq_num r

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1
