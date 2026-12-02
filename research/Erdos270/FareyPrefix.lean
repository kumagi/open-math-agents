import ModularTail

/-! Farey brackets exclude every denominator below one bound for all
monotone continuations of a finite prefix. -/
namespace Erdos270Modular
open Finset Filter Plateau270

lemma scaled_prefix_bounds {f : ℕ → ℕ} (hf : Monotone f) {n : ℕ} (ho : 2 ≤ f (n+1)) :
    (numerator f n:ℝ) < denominator f n * Erdos270.series f ∧
    (denominator f n * Erdos270.series f-(numerator f n:ℝ))*(nextDen f n:ℝ) ≤ denominator f n := by
  let t := fun i => term i (f (i+1))
  obtain ⟨hs,hpos,hb⟩ := tail_bounds f hf ho
  have hsum := hs.sum_add_tsum_nat_add n
  rw [← series_eq f] at hsum
  have hd : 0<(denominator f n:ℝ) := by exact_mod_cast denom_pos f n
  have he : (0:ℝ)<nextDen f n := by exact_mod_cast Nat.mul_pos (by omega : 0<f (n+1)-1) (ppos _ _)
  change (∑' i,t (i+n)) ≤ _ at hb
  have heq : denominator f n * Erdos270.series f - (numerator f n:ℝ) =
      denominator f n * ∑' i,t (i+n) := by
    rw [← hsum,numerator_eq f hf]
    dsimp only [t]
    ring
  constructor
  · have hp := mul_pos hd hpos
    linarith
  · rw [heq,mul_assoc]
    apply (show ∀ {v : ℝ}, v ≤ 1 → (denominator f n:ℝ)*v ≤ denominator f n from fun hv => by
      simpa using mul_le_mul_of_nonneg_left hv hd.le)
    exact (le_div_iff₀ he).mp (by simpa only [one_div] using hb)

theorem farey_denominator {a b c d q : ℕ} {S : ℝ} {z : ℤ}
    (hdet : b*c=a*d+1) (hq : 0<q) (hz : (q:ℝ)*S=z)
    (hl : (a:ℝ)<b*S) (hu : (d:ℝ)*S<c) : b+d ≤ q := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have lo : (a:ℝ)*q < (b:ℝ)*z := by rw [← hz]; nlinarith only [mul_lt_mul_of_pos_right hl hq']
  have hi : (d:ℝ)*z < (c:ℝ)*q := by rw [← hz]; nlinarith only [mul_lt_mul_of_pos_right hu hq']
  have h1 : (a:ℤ)*q<(b:ℤ)*z := by exact_mod_cast lo
  have h2 : (d:ℤ)*z<(c:ℤ)*q := by exact_mod_cast hi
  have h3 : (b:ℤ)*c=(a:ℤ)*d+1 := by exact_mod_cast hdet
  have h4 := mul_le_mul_of_nonneg_left (show (1:ℤ)≤b*z-a*q by omega) (Int.natCast_nonneg d)
  have h5 := mul_le_mul_of_nonneg_left (show (1:ℤ)≤c*q-d*z by omega) (Int.natCast_nonneg b)
  have heq : (q:ℤ)=d*(b*z-a*q)+b*(c*q-d*z) := by linear_combination -(q:ℤ)*h3
  exact_mod_cast (show (b:ℤ)+d≤q by linarith)

theorem denominator_of_bracket {f : ℕ → ℕ} (hf : Monotone f) {n a b c d : ℕ}
    (ho : 2 ≤ f (n+1)) (hb : 0<b) (hdet : b*c=a*d+1)
    (hl : a*denominator f n ≤ b*numerator f n)
    (hu : d*(numerator f n*nextDen f n+denominator f n)<c*denominator f n*nextDen f n)
    {q : ℕ} {z : ℤ} (hq : 0<q) (hz : (q:ℝ)*Erdos270.series f=z) : b+d≤q := by
  let D : ℝ := denominator f n
  let T : ℝ := nextDen f n
  let A : ℝ := numerator f n
  let S := Erdos270.series f
  have hD : 0<D := by dsimp [D]; exact_mod_cast denom_pos f n
  have hT : 0<T := by dsimp [T,nextDen]; exact_mod_cast Nat.mul_pos (by omega : 0<f (n+1)-1) (ppos _ _)
  obtain ⟨h1,h2⟩ := scaled_prefix_bounds hf ho
  change A<D*S at h1
  change (D*S-A)*T ≤ D at h2
  apply farey_denominator hdet hq hz
  · have l1 : (a:ℝ)*D ≤ b*A := by dsimp [D,A]; exact_mod_cast hl
    have l2 := mul_lt_mul_of_pos_left h1 (show (0:ℝ)<b by exact_mod_cast hb)
    apply (mul_lt_mul_iff_left₀ hD).mp
    linarith only [l1,l2]
  · have u1 : (d:ℝ)*(A*T+D)<c*D*T := by dsimp [D,A,T]; exact_mod_cast hu
    have u2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d (α:=ℝ))
    apply (mul_lt_mul_iff_left₀ (mul_pos hD hT)).mp
    linarith only [u1,u2]

/-- Transfer strict bracket bounds using only the first n+1 values of an order. -/
theorem prefix_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1≤j → j≤n+1 → f j=g j)
    (hn : 0<n) : denominator f n=denominator g n ∧ numerator f n=numerator g n ∧
      nextDen f n=nextDen g n := by
  have hD : denominator f n=denominator g n := by
    unfold denominator; rw [h n hn (by omega)]
  refine ⟨hD,?_,?_⟩
  · unfold numerator
    apply sum_congr rfl
    intro i hi
    rw [hD,h (i+1) (by omega) (by have := mem_range.mp hi; omega)]
  · unfold nextDen
    rw [h (n+1) (by omega) le_rfl]

#print axioms denominator_of_bracket
end Erdos270Modular
