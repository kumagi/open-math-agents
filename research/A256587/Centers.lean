import Mathlib

/-! Explicit representations for exceptional centers of OEIS A256587. -/
namespace A256587Centers

def term (i : ℕ) := (i+1)*(i+2)/4

def medianScreen (test : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ j m : ℕ, Odd (term (j+1)) ∧ n=term (j+1)+m ∧
    2*term j < m ∧ m < 2*term (j+2) ∧ test m

def shell (b m p q cap lower : ℕ) : Prop :=
  ∃ y : ℕ, let rest := 16*m+p+b*q-b*y^2
    b*y^2 ≤ 16*m+p+b*q ∧ y^2%16=q ∧ IsSquare rest ∧
      rest%16=p ∧ rest/16 ≤ cap ∧ lower ≤ y^2/16

def represented (n : ℕ) : Prop :=
  ∃ j m p q : ℕ, Odd (term j) ∧ n=term j+m ∧ (p=1 ∨ p=9) ∧ (q=1 ∨ q=9) ∧
    shell 1 m p q (term j) (term j)

lemma term_mono : Monotone term :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

theorem screen_center {test : ℕ → Prop} {k : ℕ} (hs : medianScreen test (3*term k)) :
    Odd (term k) := by
  obtain ⟨j,m,ho,hn,hlo,hhi,_⟩ := hs
  obtain h|h|h := lt_trichotomy (j+1) k
  · have h₁ := term_mono (show j+2≤k by omega)
    have h₂ := term_mono h.le
    omega
  · rwa [h] at ho
  · have h₁ := term_mono (show k≤j by omega)
    have h₂ := term_mono h.le
    omega

theorem no_screen_even (test : ℕ → Prop) {k : ℕ} (he : Even (term k)) :
    ¬ medianScreen test (3*term k) :=
  fun h => (Nat.not_even_iff_odd.mpr (screen_center h)) he

theorem term_square (i : ℕ) : term i=(2*i+3)^2/16 := by
  have h : (2*i+3)^2=4*((i+1)*(i+2))+1 := by ring
  unfold term; rw [h]; omega

private lemma odd_square_mod {x : ℕ} (hx : x%2=1) : x^2%16=1 ∨ x^2%16=9 := by
  have h := (Nat.mod_modEq x 16).pow 2
  have he : x%16<16 := Nat.mod_lt _ (by decide)
  change (x%16)^2%16=x^2%16 at h
  rw [← h]
  interval_cases hh : x%16 <;> norm_num at * <;> omega

/-- The finite residue check includes the change in parity of the median.
The homogeneous equation supplies an identity at every scale. -/
structure Witness (d : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  minMedian : 3≤b
  sortedAB : a≤b
  sortedBC : b≤c
  oddMedian : b%2=1
  squares : a^2+b^2+c^2=3*d^2
  residues : ∀ r : Fin 32, r.val%2=1 →
    (a*r.val)^2%16=(d*r.val)^2%16 ∧ (b*r.val)^2%16=(d*r.val)^2%16 ∧
    (c*r.val)^2%16=(d*r.val)^2%16 ∧
    ((d*r.val)^2/16%2=0 → (b*r.val)^2/16%2=1)

theorem covers_center {d k : ℕ} (w : Witness d) (hd : d ∣ 2*k+3)
    (he : Even (term k)) : represented (3*term k) := by
  obtain ⟨u,hu⟩ := hd
  have hpos : 0<u := by
    by_contra! h
    have h0 : u=0 := by omega
    rw [h0,Nat.mul_zero] at hu
    omega
  have hod : u%2=1 := by
    have hodd : (d*u)%2=1 := by rw [← hu]; omega
    rw [Nat.mul_mod] at hodd
    by_contra! hn
    have : u%2=0 := by omega
    simp [this] at hodd
  let r : Fin 32 := ⟨u%32,Nat.mod_lt _ (by decide)⟩
  have hm (a : ℕ) : (a*r.val)^2 ≡ (a*u)^2 [MOD 32] :=
    ((Nat.mod_modEq u 32).mul_left a).pow 2
  have h16 (a : ℕ) : (a*r.val)^2%16=(a*u)^2%16 := (hm a).of_dvd (by decide : 16 ∣ 32)
  have h32 (a : ℕ) : (a*r.val)^2%32=(a*u)^2%32 := hm a
  obtain ⟨ha,hb,hc,hmiddle⟩ := w.residues r (by dsimp [r]; omega)
  rw [h16,h16] at ha hb hc
  have hcenter : term k=(d*u)^2/16 := by rw [term_square,hu]
  have hpar : (d*u)^2/16%2=0 := by rw [← hcenter]; exact Nat.even_iff.mp he
  have hmid : (w.b*u)^2/16%2=1 := by
    have hd32 := h32 d
    have hb32 := h32 w.b
    have hh := hmiddle (by omega)
    omega
  have hoddMid : (w.b*u)%2=1 := by rw [Nat.mul_mod,w.oddMedian,hod]
  have hge : 3≤w.b*u := w.minMedian.trans (Nat.le_mul_of_pos_right _ hpos)
  let j := (w.b*u-3)/2
  have hj : 2*j+3=w.b*u := by dsimp [j]; omega
  have hterm : term j=(w.b*u)^2/16 := by rw [term_square,hj]
  let A := (w.a*u)^2
  let B := (w.b*u)^2
  let C := (w.c*u)^2
  let D := (d*u)^2
  have heq : A+B+C=3*D := by
    dsimp [A,B,C,D]; simp only [mul_pow]
    linear_combination (u^2)*w.squares
  have hsum : A/16+B/16+C/16=3*(D/16) := by change A%16=D%16 at ha; change B%16=D%16 at hb; change C%16=D%16 at hc; omega
  have hpq : D%16=1 ∨ D%16=9 := odd_square_mod (by rw [← hu]; omega)
  have hro : A≤B := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ w.sortedAB) _
  have hso : B≤C := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ w.sortedBC) _
  change A%16=D%16 at ha
  change C%16=D%16 at hc
  change term k=D/16 at hcenter
  change term j=B/16 at hterm
  refine ⟨j,A/16+C/16,D%16,D%16,Nat.odd_iff.mpr (by rw [hterm]; exact hmid),by omega,hpq,hpq,w.c*u,?_⟩
  simp only [one_mul]
  change C≤16*(A/16+C/16)+D%16+D%16 ∧ C%16=D%16 ∧
    IsSquare (16*(A/16+C/16)+D%16+D%16-C) ∧ _ ∧ _ ∧ _
  have hrest : 16*(A/16+C/16)+D%16+D%16-C=A := by omega
  rw [hrest]
  exact ⟨by omega,hc,⟨w.a*u,by simp [A,pow_two]⟩,ha,by omega,by omega⟩

#print axioms no_screen_even
#print axioms covers_center
end A256587Centers
