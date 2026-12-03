import WeightedDescent

namespace A256587SquareExceptions
open A256587TernaryLaw

private theorem square_mod (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
  have t : ∀ r : Fin 4, (r:ℕ)^2%4=0 ∨ (r:ℕ)^2%4=1 := by decide
  have h := t ⟨a%4,by omega⟩
  dsimp only at h
  simpa only [Nat.pow_mod, Nat.mod_mod] using h

private theorem component (a b q : ℕ) (ha : a≠0) (hb : b≠0)
    (hab : a+b=q) (hq : ∀ p : ℕ, p.Prime → p%4=3 → ¬p∣q)
    (rep : ∃ x y : ℕ, a*b=x^2+y^2) : ∃ x y : ℕ, a=x^2+y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hfour
  have pp := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨pp⟩
  have hpa := Nat.dvd_of_mem_primeFactors hp
  have hpb : ¬p∣b := fun hh => hq p pp hfour (hab ▸ dvd_add hpa hh)
  have hmem : p ∈ (a*b).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pp,dvd_mul_of_dvd_left hpa b,mul_ne_zero ha hb⟩
  have h := Nat.eq_sq_add_sq_iff.mp rep p hmem hfour
  simpa only [padicValNat.mul ha hb,padicValNat.eq_zero_of_not_dvd hpb,add_zero] using h

private theorem unpaired (q w b z : ℕ) (hq : q%4=1)
    (hp : ∀ p : ℕ, p.Prime → p%4=3 → ¬p∣q)
    (hw : w%2=1) (hz : z%2=1) (h : q^2=w^2+4*(b^2+z^2)) : False := by
  have hq8 : q^2%8=1 := by
    have r : q%8=1 ∨ q%8=5 := by omega
    rcases r with r|r <;> rw [Nat.pow_mod, r]
  have odd_sq (x : ℕ) (hx : x%2=1) : x^2%8=1 := by
    have r : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
    rcases r with r|r|r|r <;> rw [Nat.pow_mod,r]
  have hw8 := odd_sq w hw
  have hz8 := odd_sq z hz
  have hb4 := square_mod b
  have hpos : w<q := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  let a := (q-w)/2
  let c := (q+w)/2
  have e1 : 2*a+w=q := by dsimp [a]; omega
  have e2 : 2*c=q+w := by dsimp [c]; omega
  have hac : a+c=q := by omega
  have hprod : a*c=b^2+z^2 := by
    nlinarith only [h,congrArg (fun x : ℕ => x*(2*c)) e1,
      congrArg (fun x : ℕ => q*x) e2,congrArg (fun x : ℕ => w*x) e2]
  have ha : a≠0 := by omega
  have hc : c≠0 := by omega
  obtain ⟨u,v,hu⟩ := component a c q ha hc hac hp ⟨b,z,hprod⟩
  obtain ⟨s,t,hs⟩ := component c a q hc ha (by omega) hp ⟨b,z,by simpa [mul_comm] using hprod⟩
  have hu4 := square_mod u
  have hv4 := square_mod v
  have hs4 := square_mod s
  have ht4 := square_mod t
  have hh4 : a*c%4=2 := by omega
  rw [Nat.mul_mod] at hh4
  have ar : a%4=0 ∨ a%4=1 ∨ a%4=2 := by omega
  have cr : c%4=0 ∨ c%4=1 ∨ c%4=2 := by omega
  rcases ar with h1|h1|h1 <;> rcases cr with h2|h2|h2 <;> rw [h1,h2] at hh4 <;> omega

private theorem shell_order (q x y z : ℕ) (hxy : y≤x)
    (hq : q%4=1) (hp : ∀ p : ℕ, p.Prime → p%4=3 → ¬p∣q)
    (hx : x%2=1) (hy : y%2=1) (hz : z%2=1)
    (h : 2*q^2=x^2+y^2+8*z^2) : False := by
  let a := (x+y)/2
  let b := (x-y)/2
  have ea : 2*a=x+y := by dsimp [a]; omega
  have eb : 2*b+y=x := by dsimp [b]; omega
  have he : q^2=a^2+b^2+4*z^2 := by
    nlinarith only [h,congrArg (fun w : ℕ => w^2) ea,congrArg (fun w : ℕ => w^2) eb,
      congrArg (fun w : ℕ => y*w) eb]
  by_cases ho : a%2=1
  · have hb : b=2*(b/2) := by omega
    exact unpaired q a (b/2) z hq hp ho hz (by rw [hb] at he; nlinarith only [he])
  · have ha : a=2*(a/2) := by omega
    have hb : b%2=1 := by omega
    exact unpaired q b (a/2) z hq hp hb hz (by rw [ha] at he; nlinarith only [he])

theorem shell (q x y z : ℕ) (hq : q%4=1) (hp : ∀ p : ℕ, p.Prime → p%4=3 → ¬p∣q)
    (hx : x%2=1) (hy : y%2=1) (hz : z%2=1)
    (h : 2*q^2=x^2+y^2+8*z^2) : False := by
  rcases le_total y x with hh|hh
  · exact shell_order q x y z hh hq hp hx hy hz h
  · exact shell_order q y x z hh hq hp hy hx hz (by omega)


private theorem coordinate (i t r : ℕ) (htr : (t=4 ∧ r=1) ∨ (t=1 ∧ r=9))
    (hi : summand i%5=t) : ∃ x : ℕ, x%2=1 ∧ 25*x^2=16*summand i+r := by
  let a := i%20
  let k := i/20
  have ei : a+20*k=i := Nat.mod_add_div _ _
  have hs := A256587CompositeLaw.shift a 5 k
  change summand (a+20*k)=_ at hs
  rw [ei] at hs
  have tab : ∀ j : Fin 20,
      (summand j%5=4 → (2*(j:ℕ)+3)%5=0 ∧ (2*(j:ℕ)+3)^2=16*summand j+1) ∧
      (summand j%5=1 → (2*(j:ℕ)+3)%5=0 ∧ (2*(j:ℕ)+3)^2=16*summand j+9) := by decide
  have tb := tab ⟨a,by dsimp [a]; omega⟩
  dsimp only at tb
  obtain ⟨hd,hr⟩ : (2*a+3)%5=0 ∧ (2*a+3)^2=16*summand a+r := by
    rcases htr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact tb.1 (by omega)
    · exact tb.2 (by omega)
  let x := (2*i+3)/5
  have ex : 5*x=2*i+3 := by dsimp [x]; omega
  refine ⟨x,by omega,?_⟩
  calc
    25*x^2 = (2*i+3)^2 := by rw [←ex]; ring
    _ = (2*a+3)^2+16*5*(2*a*k+3*k+20*k^2) := by rw [←ei]; ring
    _ = _ := by omega

theorem not_represented (n q : ℕ) (hn : 8*n+9=25*q^2) (hq : q%4=1)
    (hp : ∀ p : ℕ, p.Prime → p%4=3 → ¬p∣q) (i j k : ℕ)
    (hi : summand i%5=4) (hj : summand j%5=1) (hk : summand k%5=4) :
    n≠summand i+summand j+8*summand k := by
  intro h
  obtain ⟨x,hx,ex⟩ := coordinate i 4 1 (Or.inl ⟨rfl,rfl⟩) hi
  obtain ⟨y,hy,ey⟩ := coordinate j 1 9 (Or.inr ⟨rfl,rfl⟩) hj
  obtain ⟨z,hz,ez⟩ := coordinate k 4 1 (Or.inl ⟨rfl,rfl⟩) hk
  exact shell q x y z hq hp hx hy hz (by omega)

#print axioms not_represented
end A256587SquareExceptions
