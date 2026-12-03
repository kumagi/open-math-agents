import WeightTwo
import Mathlib.NumberTheory.SumTwoSquares

namespace A256587BinarySquareEight
open A256587Centers (term)
open A256587WeightTwo (low oddLow floor_coord)

private theorem from_pair {q n : ℕ} (shell : q^2=8*n+41) (x y : ℤ)
    (hn : x^2+y^2=2*(q:ℤ)^2) (hx : (x:ZMod 16)^2=9) (hy : (y:ZMod 16)^2=9) :
    ∃ i j, n+4=term i+term j := by
  have hx' : low (x:ZMod 16)=9 := by unfold low; rw [hx]; decide
  have hy' : low (y:ZMod 16)=9 := by unfold low; rw [hy]; decide
  obtain ⟨i,hi⟩ := floor_coord x (Or.inr hx')
  obtain ⟨j,hj⟩ := floor_coord y (Or.inr hy')
  rw [hi,hj,hx',hy'] at hn
  have hq : (q:ℤ)^2=8*(n:ℤ)+41 := by exact_mod_cast shell
  exact ⟨i,j,by omega⟩

private theorem lift_mod {q : ℕ} (h : q%8=3 ∨ q%8=5) : (q:ZMod 16)^2=9 := by
  have e : q%16=3 ∨ q%16=5 ∨ q%16=11 ∨ q%16=13 := by omega
  rw [←ZMod.natCast_mod q 16]
  rcases e with e|e|e|e <;> rw [e] <;> decide

private theorem flip : ∀ a b h : ZMod 16,
    (a^2+b^2=5 ∨ a^2+b^2=13) → (h^2=1 ∨ h^2=9) →
    ((a^2+b^2)*h)^2=9 ∨
    ((a^2-b^2+2*a*b)*h)^2=9 ∧ ((a^2-b^2-2*a*b)*h)^2=9 := by decide +kernel

theorem square_pair (n q : ℕ) (shell : q^2=8*n+41)
    (h : q%8=3 ∨ q%8=5 ∨ ∃ p : ℕ, p.Prime ∧ p%8=5 ∧ p∣q) :
    ∃ i j, n+4=term i+term j := by
  have direct (h : (q:ZMod 16)^2=9) : ∃ i j, n+4=term i+term j := by
    exact from_pair shell q q (by ring) (by simpa using h) (by simpa using h)
  rcases h with h|h|⟨p,hp,h5,t,ht⟩
  · exact direct (lift_mod (Or.inl h))
  · exact direct (lift_mod (Or.inr h))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have pq : (p:ZMod 16)=5 ∨ (p:ZMod 16)=13 := by
    have e : p%16=5 ∨ p%16=13 := by omega
    rw [←ZMod.natCast_mod p 16]
    rcases e with e|e <;> rw [e] <;> decide
  have ab : (a:ZMod 16)^2+(b:ZMod 16)^2=(p:ZMod 16) := by
    simpa using congrArg (fun j:ℕ => (j:ZMod 16)) hab
  have hmod : t%2=1 := by
    by_contra! he
    have zero : t%2=0 := by omega
    have eq : q%2=0 := by rw [ht,Nat.mul_mod,zero]; simp
    have sq := Nat.pow_mod q 2 2
    rw [eq] at sq
    omega
  have th : (t:ZMod 16)^2=1 ∨ (t:ZMod 16)^2=9 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, t=j+j+1 := ⟨t/2,by omega⟩
    have tab : ∀ j : ZMod 16, (j+j+1)^2=1 ∨ (j+j+1)^2=9 := by decide
    simpa [hj] using tab (j:ZMod 16)
  have tab := flip a b t (ab ▸ pq) th
  rcases tab with hx|⟨hx,hy⟩
  · apply direct
    simpa only [ht,Nat.cast_mul,ab] using hx
  · let A : ℤ := (a:ℤ)^2-(b:ℤ)^2
    let B : ℤ := 2*(a:ℤ)*b
    have pp : (a:ℤ)^2+(b:ℤ)^2=(p:ℤ) := by exact_mod_cast hab
    apply from_pair shell ((A+B)*t) ((A-B)*t)
    · rw [ht,Nat.cast_mul,←pp]
      dsimp only [A,B]
      ring
    · simpa [A,B] using hx
    · simpa [A,B] using hy

#print axioms square_pair
end A256587BinarySquareEight
