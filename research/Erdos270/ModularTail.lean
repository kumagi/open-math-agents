import JumpBound

/-! A certificate using only natural numbers excludes a specified denominator
from a monotone factorial series. -/
namespace Erdos270Modular
open Filter Finset Plateau270 Erdos270Jumps

def denominator (f : ℕ → ℕ) (n : ℕ) : ℕ := prefixDen n (f n)

def numerator (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, denominator f n / P i (f (i+1))

def nextDen (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (f (n+1)-1)*P n (f (n+1)-1)

/-- The distance in the common prefix denominator to the next integer
strictly above the scaled prefix. -/
def gap (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  denominator f n - (q*numerator f n) % denominator f n

def certificate (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  2 ≤ f (n+1) ∧ q*denominator f n < gap q f n * nextDen f n

lemma denom_pos (f : ℕ → ℕ) (n : ℕ) : 0 < denominator f n :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.lcmUpto_pos _)

lemma numerator_eq (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    (numerator f n:ℝ) = denominator f n * ∑ i ∈ range n, term i (f (i+1)) := by
  unfold numerator
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold denominator
  rw [Nat.cast_div (prefix_dvd f hf (mem_range.mp hi)) (by exact_mod_cast (ppos i (f (i+1))).ne')]
  rfl

lemma gap_identity (q : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    q*numerator f n+gap q f n = (q*numerator f n / denominator f n +1)*denominator f n := by
  let a := q*numerator f n
  let d := denominator f n
  have h := Nat.div_add_mod a d
  have hr : a%d < d := Nat.mod_lt a (denom_pos f n)
  change a+(d-a%d)=(a/d+1)*d
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d) d]
  omega

lemma series_eq (f : ℕ → ℕ) :
    Erdos270.series f = ∑' i, term i (f (i+1)) := by
  unfold Erdos270.series term
  simp only [Erdos270Records.P_eq_prod,Nat.cast_prod]

lemma tail_bounds (f : ℕ → ℕ) (hf : Monotone f) {n : ℕ} (horder : 2 ≤ f (n+1)) :
    let t := fun i => term i (f (i+1))
    Summable t ∧ 0 < (∑' i,t (i+n)) ∧ (∑' i,t (i+n)) ≤ (nextDen f n:ℝ)⁻¹ := by
  let t := fun i => term i (f (i+1))
  have hp (i : ℕ) : 0<t i := inv_pos.mpr (by exact_mod_cast ppos _ _)
  let k := f (n+1)-2
  have hr : f (n+1)=k+2 := by dsimp [k]; omega
  have hmaj (i : ℕ) : t (i+n) ≤ term (i+n) (k+2) := by
    apply (anti _).antitone
    rw [← hr]
    exact hf (by omega)
  have hs := (constant_tail n k).summable.of_nonneg_of_le (fun i => (hp (i+n)).le) hmaj
  have hden : den n k = nextDen f n := by unfold den nextDen; rw [hr]; rfl
  refine ⟨(summable_nat_add_iff n).mp hs,hs.tsum_pos (fun i => (hp _).le) 0 (hp _),?_⟩
  have hb := hs.tsum_le_tsum hmaj (constant_tail n k).summable
  rw [(constant_tail n k).tsum_eq] at hb
  simpa only [tail,hden] using hb

/-- One finite witness rules out every rational with this denominator. -/
theorem excludes_integer {q n : ℕ} {f : ℕ → ℕ} (hf : Monotone f) (hq : 0<q)
    (hc : certificate q f n) (z : ℤ) : (q:ℝ)*Erdos270.series f ≠ z := by
  intro hz
  obtain ⟨ho,hcert⟩ := hc
  let D := denominator f n
  let A := q*numerator f n
  let v := A / D
  let t := fun i => term i (f (i+1))
  let T := ∑' i,t (i+n)
  have hd : 0<(D:ℝ) := by exact_mod_cast denom_pos f n
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have he : 0<(nextDen f n:ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<f (n+1)-1) (ppos _ _)
  obtain ⟨hs,hpos,ht⟩ := tail_bounds f hf ho
  have hsum := hs.sum_add_tsum_nat_add n
  change (∑ i ∈ range n, t i) + T = _ at hsum
  rw [← series_eq f] at hsum
  have ha := numerator_eq f hf n
  change (numerator f n:ℝ) = (D:ℝ)*∑ i ∈ range n,t i at ha
  have hsplit : (z:ℝ)*D = (A:ℝ)+(q:ℝ)*D*T := by
    dsimp only [A]; push_cast
    rw [ha,← hz,← hsum]; ring
  have hub := mul_le_mul_of_nonneg_left ht (mul_pos hq' hd).le
  change (q:ℝ)*D*T ≤ (q:ℝ)*D*(nextDen f n:ℝ)⁻¹ at hub
  have hbound : (q:ℝ)*D*T < gap q f n :=
    hub.trans_lt (by rw [← div_eq_mul_inv,div_lt_iff₀ he]; exact_mod_cast hcert)
  have hgap : (A:ℝ)+(gap q f n:ℝ) = ((v:ℝ)+1)*D := by exact_mod_cast gap_identity q f n
  have hdv : (v:ℝ)*D ≤ A := by exact_mod_cast Nat.div_mul_le_self A D
  have hpos' := mul_pos (mul_pos hq' hd) hpos
  have lo : (v:ℝ)<z := (mul_lt_mul_iff_left₀ hd).mp (by linarith)
  have hi : (z:ℝ)<(v:ℝ)+1 := (mul_lt_mul_iff_left₀ hd).mp (by linarith)
  have loi : (v:ℤ)<z := by exact_mod_cast lo
  have hii : z<(v:ℤ)+1 := by exact_mod_cast hi
  omega

theorem irrational_of_certificates {f : ℕ → ℕ} (hf : Monotone f)
    (hw : ∀ q : ℕ, 0<q → ∃ n, certificate q f n) : Irrational (Erdos270.series f) := by
  by_contra hr
  obtain ⟨r,hr⟩ := not_not.mp hr
  obtain ⟨n,hn⟩ := hw r.den (Rat.den_pos r)
  apply excludes_integer hf (Rat.den_pos r) hn r.num
  rw [← hr,mul_comm]
  exact_mod_cast Rat.mul_den_eq_num r

#print axioms irrational_of_certificates
end Erdos270Modular
