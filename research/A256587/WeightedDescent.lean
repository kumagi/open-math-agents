import CompositeLaw

namespace A256587WeightedDescent
open A256587TernaryLaw

def Q (a b c : ℕ) := a^2+3*b^2+9*c^2

private theorem thirds (a b c : ℕ) (h : Q a b c%27=0) :
    a%3=0 ∧ b%3=0 ∧ c%3=0 := by
  have tab : ∀ i j k : Fin 27, Q i j k%27=0 →
      (i:ℕ)%3=0 ∧ (j:ℕ)%3=0 ∧ (k:ℕ)%3=0 := by decide +kernel
  have hr : Q a b c%27=Q (a%27) (b%27) (c%27)%27 := by
    simp only [Q,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]
  obtain ⟨ha,hb,hc⟩ := tab ⟨a%27,by omega⟩ ⟨b%27,by omega⟩ ⟨c%27,by omega⟩ (by simpa only [←hr] using h)
  dsimp only at ha hb hc
  omega

private theorem divide (a b c : ℕ) (h : Q a b c%27=0) :
    Q a b c=9*Q (a/3) (b/3) (c/3) ∧
    a=3*(a/3) ∧ b=3*(b/3) ∧ c=3*(c/3) := by
  obtain ⟨ha,hb,hc⟩ := thirds a b c h
  have ea : a=3*(a/3) := by omega
  have eb : b=3*(b/3) := by omega
  have ec : c=3*(c/3) := by omega
  refine ⟨?_,ea,eb,ec⟩
  conv_lhs => rw [ea,eb,ec]
  unfold Q
  ring

private theorem bounded {x : ℕ} (h : x^2≤45) : x<7 := by
  by_contra! hbad
  have := Nat.pow_le_pow_left hbad 2
  omega

theorem impossible (k a b c : ℕ) (h : Q a b c=45*81^k)
    (ha : a^2%16=1) (hb : b^2%16=1) (hc : c^2%16=1) : False := by
  induction k generalizing a b c with
  | zero =>
    have hh : a^2+3*b^2+9*c^2=45 := by simpa [Q] using h
    have tab : ∀ x y z : Fin 7, Q x y z=45 → (x:ℕ)^2%16=1 →
        (y:ℕ)^2%16=1 → (z:ℕ)^2%16=1 → False := by decide
    exact tab ⟨a,bounded (by omega)⟩ ⟨b,bounded (by omega)⟩ ⟨c,bounded (by omega)⟩ (by simpa using h) ha hb hc
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨hq,ea,eb,ec⟩ := divide a b c (by omega)
    obtain ⟨ht,fa,fb,fc⟩ := divide (a/3) (b/3) (c/3) (by omega)
    have carry (x : ℕ) (e : x=3*(x/3)) (f : x/3=3*(x/3/3)) (hx : x^2%16=1) :
        (x/3/3)^2%16=1 := by
      have t : x=9*(x/3/3) := by omega
      have ts := congrArg (fun z : ℕ => z^2) t
      simp only [mul_pow] at ts
      norm_num at ts
      omega
    exact ih _ _ _ (by omega) (carry a ea fa ha) (carry b eb fb hb) (carry c ec fc hc)

def exceptional : ℕ → ℕ
  | 0 => 2
  | k+1 => 81*exceptional k+65

theorem norm_formula (k : ℕ) : 16*exceptional k+13=45*81^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [exceptional,pow_succ]; omega

theorem low_one (i : ℕ) (h : summand i%3=2) : (2*i+3)^2=16*summand i+1 := by
  have tab : ∀ j : Fin 36, summand j%3=2 → (2*(j:ℕ)+3)^2=16*summand j+1 := by decide
  let r := i%36
  let k := i/36
  have hs := shift36 r k
  have hi : r+36*k=i := Nat.mod_add_div _ _
  rw [hi] at hs
  have hh := tab ⟨r,by dsimp [r]; omega⟩ (by dsimp only; omega)
  dsimp only at hh
  calc
    (2*i+3)^2 = (2*r+3)^2+16*9*(2*r*k+3*k+36*k^2) := by rw [←hi]; ring
    _ = _ := by omega

theorem missing (k i j l : ℕ) (hi : summand i%3=2) (hj : summand j%3=2)
    (hl : summand l%3=2) : exceptional k ≠ summand i+3*summand j+9*summand l := by
  intro he
  have ha := low_one i hi
  have hb := low_one j hj
  have hc := low_one l hl
  have hn := norm_formula k
  exact impossible k (2*i+3) (2*j+3) (2*l+3) (by unfold Q; omega)
    (by omega) (by omega) (by omega)

#print axioms missing
end A256587WeightedDescent
