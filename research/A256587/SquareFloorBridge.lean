import SquareConstruction
import SquareExceptions

namespace A256587SquareConstruction
open A256587TernaryLaw

private theorem abs_class (a : ℤ) (b : Bool) (h : rootClass b (a:ZMod 8)=true) :
    rootClass b (a.natAbs:ZMod 8)=true := by
  have tab : ∀ b : Bool, ∀ z : ZMod 8, rootClass b (-z) = rootClass b z := by decide
  rcases Int.natAbs_eq a with he|he
  · rw [he] at h
    simpa only [Int.cast_natCast] using h
  · rw [he] at h
    simpa only [Int.cast_neg,Int.cast_natCast,tab] using h

private theorem coordinate (x : ℤ) (b : Bool) (hc : rootClass b (x:ZMod 8)=true) :
    ∃ i : ℕ, 25*x.natAbs^2=16*summand i+(if b then 1 else 9) ∧
      summand i%5=(if b then 4 else 1) := by
  have h := abs_class x b hc
  let u := x.natAbs
  change rootClass b (u:ZMod 8)=true at h
  rw [←ZMod.natCast_mod u 8] at h
  have residues : (b=true ∧ (u%8=3 ∨ u%8=5)) ∨
      (b=false ∧ (u%8=1 ∨ u%8=7)) := by
    have tab : ∀ b : Bool, ∀ r : Fin 8, rootClass b ((r:ℕ):ZMod 8)=true →
        (b=true ∧ ((r:ℕ)=3 ∨ (r:ℕ)=5)) ∨ (b=false ∧ ((r:ℕ)=1 ∨ (r:ℕ)=7)) := by decide
    exact tab b ⟨u%8,Nat.mod_lt _ (by decide)⟩ h
  let i := (5*u-3)/2
  have eqi : 2*i+3=5*u := by dsimp [i]; rcases residues with ⟨_,h|h⟩|⟨_,h|h⟩ <;> omega
  have prod : (2*i+3)^2 = 4*((i+1)*(i+2))+1 := by ring
  have congr : (25*u^2)%16=(if b then 1 else 9) := by
    have tab (t : ℕ) : (25*(t+8*(u/8))^2)%16=(25*t^2)%16 := by
      rw [show 25*(t+8*(u/8))^2=25*t^2+(25*t*(u/8)+100*(u/8)^2)*16 by ring]
      simp
    have hr : u%8+8*(u/8)=u := Nat.mod_add_div _ _
    have e := tab (u%8)
    rw [hr] at e
    rcases residues with ⟨rfl,h|h⟩|⟨rfl,h|h⟩ <;> rw [e,h] <;> decide
  have sq : (2*i+3)^2=25*u^2 := by rw [eqi]; ring
  change ∃ i : ℕ, 25*u^2=16*summand i+(if b then 1 else 9) ∧
    summand i%5=(if b then 4 else 1)
  refine ⟨i,?_⟩
  unfold summand
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at congr ⊢ <;> omega


def floorRep (n : ℕ) : Prop :=
  ∃ i j k, summand i%5=4 ∧ summand j%5=1 ∧ summand k%5=4 ∧
    n=summand i+summand j+8*summand k

private theorem sum_identity {a b c Q n r s t : ℕ}
    (h : a+b+8*c=2*Q) (hn : 8*n+9=25*Q)
    (ha : 25*a=16*r+1) (hb : 25*b=16*s+9) (hc : 25*c=16*t+1) :
    n=r+s+8*t := by omega

private theorem to_floors (q n : ℕ) (hn : 8*n+9=25*q^2) (h : represented q true) :
    floorRep n := by
  obtain ⟨⟨x,y,z⟩,he,hf⟩ := h
  simp only [fits,cast8,Bool.and_eq_true,Bool.or_eq_true,Bool.not_true] at hf
  have eqn : x.natAbs^2+y.natAbs^2+8*z.natAbs^2=2*q^2 := by
    dsimp [norm] at he
    have abs_sq (t : ℤ) : (t.natAbs:ℤ)^2=t^2 := by
      rw [Int.natCast_natAbs,sq_abs]
    exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+8*(z.natAbs:ℤ)^2=2*(q:ℤ)^2 by
      simpa only [abs_sq] using he)
  obtain ⟨k,hk,rk⟩ := coordinate z true hf.1
  rcases hf.2 with ⟨hx,hy⟩|⟨hy,hx⟩
  · obtain ⟨i,hi,ri⟩ := coordinate x true hx
    obtain ⟨j,hj,rj⟩ := coordinate y false hy
    exact ⟨i,j,k,ri,rj,rk,sum_identity eqn hn hi hj hk⟩
  · obtain ⟨i,hi,ri⟩ := coordinate y true hy
    obtain ⟨j,hj,rj⟩ := coordinate x false hx
    exact ⟨i,j,k,ri,rj,rk,sum_identity (by simpa only [add_comm (y.natAbs^2) (x.natAbs^2)] using eqn) hn hi hj hk⟩

private theorem one_mod_four (q : ℕ) (ho : q%2=1)
    (none : ∀ p : ℕ, p.Prime → p%4=3 → ¬p∣q) : q%4=1 := by
  induction q using Nat.recOnMul with
  | zero => omega
  | one => decide
  | prime p hp =>
    have h := none p hp
    by_contra! hh
    exact h (by omega) dvd_rfl
  | mul a b ha hb =>
    have odd_factors : a%2=1 ∧ b%2=1 := by
      rw [Nat.mul_mod] at ho
      constructor <;> by_contra! hh
      · have he : a%2=0 := by omega
        simp [he] at ho
      · have he : b%2=0 := by omega
        simp [he] at ho
    have ra := ha odd_factors.1 (fun p hp ht hd => none p hp ht (dvd_mul_of_dvd_left hd b))
    have rb := hb odd_factors.2 (fun p hp ht hd => none p hp ht (dvd_mul_of_dvd_right hd a))
    rw [Nat.mul_mod,ra,rb]

theorem exact_floor_criterion (n q : ℕ) (hodd : q%2=1) (hn : 8*n+9=25*q^2) :
    floorRep n ↔ q≠3 ∧ ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p∣q := by
  constructor
  · rintro ⟨i,j,k,hi,hj,hk,e⟩
    constructor
    · rintro rfl
      norm_num at hn
      omega
    · by_contra! h
      have none : ∀ p : ℕ, p.Prime → p%4=3 → ¬p∣q := by exact h
      exact A256587SquareExceptions.not_represented n q hn (one_mod_four q hodd none) none i j k hi hj hk e
  · rintro ⟨hq,p,_,hp,hd⟩
    exact to_floors q n hn (square_witness q p hodd hp hd hq)

#print axioms exact_floor_criterion

end A256587SquareConstruction
