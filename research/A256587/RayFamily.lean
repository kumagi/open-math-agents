import Centers

/-! A congruence family of norm denominators for the centered sieve. -/
namespace A256587Centers

private lemma lifted_eq {x y : ℕ} (h : x^2%32=y^2%32) (r : ℕ) :
    (x*r)^2%32=(y*r)^2%32 := by
  simp only [mul_pow]
  exact (show x^2 ≡ y^2 [MOD 32] from h).mul_right (r^2)

private lemma odd_sq_mod_two {r : ℕ} (hr : r%2=1) : r^2%2=1 := by
  rw [pow_two,Nat.mul_mod,hr]

private lemma repeated {x y d : ℕ} (he : 2*x^2+y^2=3*d^2)
    (hx : x^2%32=17) (hy : y^2%32=1) (hd : d^2%32=1) : Nonempty (Witness d) := by
  have h3 : 3≤x := by by_contra! h; interval_cases x <;> contradiction
  have hodd : x%2=1 := by
    have he := Nat.pow_mod x 2 2
    by_contra! hh
    have hz : x%2=0 := by omega
    rw [hz] at he
    norm_num at he
    omega
  have hshared (r : Fin 32) (hr : r.val%2=1) :
      (x*r.val)^2%16=(d*r.val)^2%16 ∧
      (y*r.val)^2%16=(d*r.val)^2%16 ∧
      ((d*r.val)^2/16%2=0 → (x*r.val)^2/16%2=1) := by
    have hr2 := odd_sq_mod_two hr
    have hrx : (x*r.val)^2%32=(17*r.val^2)%32 := by
      rw [mul_pow]
      exact (show x^2 ≡ 17 [MOD 32] from hx).mul_right _
    have hry : (y*r.val)^2%32=(d*r.val)^2%32 := lifted_eq (hy.trans hd.symm) _
    have hrd : (d*r.val)^2%32=(1*r.val^2)%32 := by
      rw [mul_pow]
      exact (show d^2 ≡ 1 [MOD 32] from hd).mul_right _
    rw [one_mul] at hrd
    have flip : ∀ j : Fin 32, j.val%2=1 → (17*j.val^2)%32=(j.val^2%32+16)%32 := by decide +kernel
    rw [flip r hr,← hrd] at hrx
    clear hr2 h3 hodd hx hy hd he hr flip
    omega
  by_cases hxy : x≤y
  · refine ⟨⟨x,x,y,h3,le_rfl,hxy,hodd,by omega,?_⟩⟩
    intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := hshared r hr
    exact ⟨h₁,h₁,h₂,h₃⟩
  · refine ⟨⟨y,x,x,h3,by omega,le_rfl,hodd,by omega,?_⟩⟩
    intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := hshared r hr
    exact ⟨h₂,h₁,h₁,h₃⟩

private lemma abs_square (x : ℤ) : ((x.natAbs^2:ℕ):ℤ)=x^2 := by
  push_cast
  rw [sq_abs]

private lemma residue_one {x t : ℤ} (h : x=16*t+1) : x.natAbs^2%32=1 := by
  have he : x^2=32*(8*t^2+t)+1 := by rw [h]; ring
  have hc := abs_square x
  omega

private lemma residue_nine {x t : ℤ} (h : x=16*t+9) : x.natAbs^2%32=17 := by
  have he : x^2=32*(8*t^2+9*t+2)+17 := by rw [h]; ring
  have hc := abs_square x
  omega

theorem norm_witness (a b : ℤ) :
    Nonempty (Witness (((8*a+1)^2+2*(8*b+4)^2).natAbs)) := by
  let s := 8*a+1
  let t := 8*b+4
  let D := s^2+2*t^2
  let X := s^2-2*t^2+2*s*t
  let Y := s^2-2*t^2-4*s*t
  change Nonempty (Witness D.natAbs)
  have h : 2*X^2+Y^2=3*D^2 := by dsimp [X,Y,D]; ring
  have hn : 2*X.natAbs^2+Y.natAbs^2=3*D.natAbs^2 := by
    exact_mod_cast (show 2*((X.natAbs^2:ℕ):ℤ)+((Y.natAbs^2:ℕ):ℤ)=3*((D.natAbs^2:ℕ):ℤ) by simpa only [abs_square] using h)
  apply repeated hn
  · apply residue_nine (t:=4*a^2+5*a-8*b^2-7*b+8*a*b-2)
    dsimp [X,s,t]; ring
  · apply residue_one (t:=4*a^2-7*a-8*b^2-10*b-16*a*b-3)
    dsimp [Y,s,t]; ring
  · apply residue_one (t:=4*a^2+a+8*b^2+8*b+2)
    dsimp [D,s,t]; ring

theorem norm_center {k : ℕ} (a b : ℤ)
    (hd : ((8*a+1)^2+2*(8*b+4)^2).natAbs ∣ 2*k+3) (he : Even (term k)) :
    represented (3*term k) :=
  (norm_witness a b).elim fun w => covers_center w hd he

#print axioms norm_witness
#print axioms norm_center
end A256587Centers
