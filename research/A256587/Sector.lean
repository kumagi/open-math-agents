import OddPolygonal
import Mathlib.FieldTheory.Finite.Basic

/-! Arithmetic at the two congruence shells for the odd-median question. -/
namespace A256587Centers

private lemma positive_term {u : ℕ} (hu : 3≤u) (hodd : u%2=1) :
    ∃ i : ℕ, term i=u^2/16 := by
  let i := (u-3)/2
  have h : 2*i+3=u := by dsimp [i]; omega
  exact ⟨i, by rw [term_square,h]⟩

private lemma sq16 (a b : ℕ) : (16*a+b)^2%32=b^2%32 := by
  rw [show (16*a+b)^2=(8*a^2+a*b)*32+b^2 by ring]
  omega

/-- Either residue shell in the positive ordered cone supplies the actual median. -/
theorem sector_bridge {n x y z : ℕ}
    (h : (x%16=3 ∧ x^2+y^2+z^2=16*n+11) ∨
         (x%16=7 ∧ x^2+y^2+z^2=16*n+3))
    (hy : y%16=7) (hz : z%16=7) (hxy : x≤y) (hyz : y≤z) : represented n := by
  have residue (u r : ℕ) (hu : u%16=r) : u^2%32=r^2%32 := by
    have h' : 16*(u/16)+r=u := by omega
    exact h' ▸ sq16 (u/16) r
  have sy : y^2%32=17 := residue y 7 hy
  have sz : z^2%32=17 := residue z 7 hz
  obtain ⟨i,hi⟩ := positive_term (u:=x) (by rcases h with h|h <;> omega) (by rcases h with h|h <;> omega)
  obtain ⟨j,hj⟩ := positive_term (u:=y) (by omega) (by omega)
  obtain ⟨k,hk⟩ := positive_term (u:=z) (by omega) (by omega)
  have h₁ : term i ≤ term j := by rw [hi,hj]; exact Nat.div_le_div_right (Nat.pow_le_pow_left hxy _)
  have h₂ : term j ≤ term k := by rw [hj,hk]; exact Nat.div_le_div_right (Nat.pow_le_pow_left hyz _)
  have ho : Odd (term j) := Nat.odd_iff.mpr (by omega)
  have hn : n=term i+term j+term k := by
    rcases h with ⟨hx,hs⟩|⟨hx,hs⟩
    · have sx : x^2%32=9 := residue x 3 hx
      omega
    · have sx : x^2%32=17 := residue x 7 hx
      omega
  exact hn ▸ from_ordered h₁ h₂ ho

/-- The free coordinate 7+16t lifts at every power of two. -/
theorem dyadic_lift (u : ℤ) (k : ℕ) : ∃ t e : ℤ, 8*t^2+7*t-u=2^k*e := by
  induction k with
  | zero => exact ⟨0,-u,by ring⟩
  | succ k ih =>
    obtain ⟨t,e,he⟩ := ih
    refine ⟨t+2^k*e,e*(4+8*t+4*2^k*e),?_⟩
    rw [pow_succ]
    linear_combination he

theorem odd_prime_start (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    ∃ x y : ZMod p, x^2+y^2+1^2=m := by
  obtain ⟨x,y,h⟩ := ZMod.sq_add_sq p (m-1)
  exact ⟨x,y,by rw [h]; ring⟩

theorem no_dyadic_square_class (n a s : ℕ) (hn : n%8=3) : n≠2^a*s^2 := by
  intro he
  cases a with
  | zero =>
    simp at he
    have h := (Nat.mod_modEq s 8).pow 2
    change (s%8)^2%8=s^2%8 at h
    have hb : s%8<8 := Nat.mod_lt _ (by decide)
    interval_cases hh : s%8 <;> norm_num at h <;> omega
  | succ a =>
    have h : n=2*(2^a*s^2) := by rw [he,pow_succ]; ring
    omega

#print axioms sector_bridge
#print axioms dyadic_lift
#print axioms odd_prime_start
#print axioms no_dyadic_square_class
end A256587Centers
