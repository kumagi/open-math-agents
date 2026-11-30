import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev

open Finset

namespace A113257PrimePowers

private theorem add_pow_of_mul_self_eq_zero {R : Type*} [CommRing R]
    (x y : R) (hy : y * y = 0) (e : ℕ) :
    (x + y)^e = x^e + (e : R) * x^(e - 1) * y := by
  cases e with
  | zero => simp
  | succ e =>
    simp only [Nat.succ_sub_one]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ (x + y), ih, pow_succ x (e + 1), pow_succ x e]
      push_cast
      linear_combination ((e : R) + 1) * x^e * hy

private theorem dvd_exponent_mul_sum {p e : ℕ} (hp : p.Prime) (he : Even e) :
    p ∣ e * ∑ j ∈ range p, j := by
  by_cases h₂ : p = 2
  · exact dvd_mul_of_dvd_left (by simpa [h₂, even_iff_two_dvd] using he) _
  · have hn : ¬ p ∣ 2 := (Nat.dvd_prime Nat.prime_two).not.mpr (not_or.mpr ⟨hp.ne_one, h₂⟩)
    have hsum : p ∣ 2 * (∑ j ∈ range p, j) := by
      rw [Nat.mul_comm, sum_range_id_mul_two]
      exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp hsum).resolve_left hn) _

/-- The linear term cancels when summing an even power over all prime-many shifts. -/
theorem primePower_linearized_sum (p k e x : ℕ) (hp : p.Prime) (hk : 2 ≤ k) (he : Even e) :
    let q := p^(k - 1) * (p - 1)
    (∑ j ∈ range p, ((x + j*q : ℕ) : ZMod (p^k))^e) =
      (p : ZMod (p^k)) * (x : ZMod (p^k))^e := by
  let q := p^(k - 1) * (p - 1)
  have hq2 : p^k ∣ q * q := by
    calc
      _ ∣ p^(2 * (k - 1)) := Nat.pow_dvd_pow p (by omega)
      _ ∣ q * q := by
        rw [Nat.mul_comm 2, pow_mul, pow_two]
        exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hq2Z : (q : ZMod (p^k)) * (q : ZMod (p^k)) = 0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hq2
  have hlin : p^k ∣ e * q * (∑ j ∈ range p, j) := by
    have h := dvd_exponent_mul_sum hp he
    have hp' : p^(k - 1)*p = p^k := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [← hp']
    calc
      _ ∣ p^(k - 1) * (e * (∑ j ∈ range p, j)) := Nat.mul_dvd_mul_left _ h
      _ ∣ _ := by
        rw [show e * q * (∑ j ∈ range p, j) =
            (p^(k - 1) * (e * (∑ j ∈ range p, j))) * (p - 1) by dsimp [q]; ring]
        exact dvd_mul_right _ _
  have hlinZ : ((e * q * (∑ j ∈ range p, j) : ℕ) : ZMod (p^k)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hlin
  have hterm (j : ℕ) : ((x + j*q : ℕ) : ZMod (p^k))^e =
      (x : ZMod (p^k))^e + (e : ZMod (p^k)) * (x : ZMod (p^k))^(e - 1) * ((j : ZMod (p^k)) * q) := by
    push_cast
    refine add_pow_of_mul_self_eq_zero _ _ ?_ _
    calc
      _ = (j : ZMod (p^k)) * j * ((q : ZMod (p^k)) * q) := by ring
      _ = _ := by rw [hq2Z, mul_zero]
  change (∑ j ∈ range p, ((x + j*q : ℕ) : ZMod (p^k))^e) = _
  simp only [hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hz : (∑ j ∈ range p, (e : ZMod (p^k)) * (x : ZMod (p^k))^(e - 1) *
      ((j : ZMod (p^k)) * q)) = 0 := by
    calc
      _ = (∑ j ∈ range p, (x : ZMod (p^k))^(e - 1) * ((e : ZMod (p^k))*q) * (j : ZMod (p^k))) :=
        sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        rw [← mul_sum]
        push_cast at hlinZ
        rw [show ((x : ZMod (p^k))^(e - 1) * ((e : ZMod (p^k))*q)) *
              (∑ j ∈ range p, (j : ZMod (p^k))) = (x : ZMod (p^k))^(e - 1) *
                ((e : ZMod (p^k))*q*(∑ j ∈ range p, (j : ZMod (p^k)))) by ring,
          hlinZ, mul_zero]
  rw [hz, add_zero]

#print axioms primePower_linearized_sum

end A113257PrimePowers
