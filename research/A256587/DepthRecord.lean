import TernaryLaw
import Centers

namespace A256587DepthRecord
open A256587TernaryLaw

def canBeSmall (r : ℕ) : Bool :=
  (Nat.sqrt (16*r+1))^2 == 16*r+1 || (Nat.sqrt (16*r+9))^2 == 16*r+9

def hit (b j : ℕ) : Bool :=
  let s := summand j
  s%2==1 && decide (s ≤ b) && decide (b ≤ 2*s) && canBeSmall (b-s)

def clearRange (b : ℕ) : ℕ → ℕ → Bool
  | 0, a => !hit b a
  | d+1, a => clearRange b d a && clearRange b d (a+2^d)

theorem clear_sound {b d a j : ℕ} (h : clearRange b d a=true)
    (low : a ≤ j) (high : j<a+2^d) : hit b j=false := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero] at high
    have e : a=j := by omega
    subst a
    simpa [clearRange] using h
  | succ d ih =>
    simp only [clearRange,Bool.and_eq_true] at h
    rw [pow_succ] at high
    by_cases left : j<a+2^d
    · exact ih h.1 low left
    · exact ih h.2 (by omega) (by omega)

private theorem small_true (i : ℕ) : canBeSmall (summand i)=true := by
  let u := 2*i+3
  have eqfloor : summand i=u^2/16 := A256587Centers.term_square i
  have table : ∀ r : Fin 16, (r:ℕ)%2=1 → (r:ℕ)^2%16=1 ∨ (r:ℕ)^2%16=9 := by decide
  have odd : (u%16)%2=1 := by dsimp [u]; omega
  have h := table ⟨u%16,by omega⟩ odd
  dsimp only at h
  have rem : u^2%16=1 ∨ u^2%16=9 := by simpa only [←Nat.pow_mod] using h
  rcases rem with h|h
  · have e : 16*summand i+1=u^2 := by omega
    simp [canBeSmall,e,Nat.sqrt_eq']
  · have e : 16*summand i+9=u^2 := by omega
    simp [canBeSmall,e,Nat.sqrt_eq']

private theorem hit_true {i j b : ℕ} (order : summand i ≤ summand j)
    (odd : Odd (summand j)) (hb : b=summand i+summand j) : hit b j=true := by
  have he : b-summand j=summand i := by omega
  obtain ⟨k,hk⟩ := odd
  have mod2 : summand j%2=1 := by omega
  simp [hit,mod2,show summand j ≤ b by omega,show b ≤ 2*summand j by omega,he,small_true]

private theorem largest_bound {i j k : ℕ}
    (h : 613751464385=summand i+summand j+summand k) : k ≤ 1566844 := by
  by_contra! large
  have high := A256587Centers.term_mono (show 1566845 ≤ k by omega)
  change summand 1566845 ≤ summand k at high
  have v : 613751464385 < summand 1566845 := by decide
  omega

private theorem bound_from_table
    (tab : ∀ a : Fin 44, clearRange (613751464385-summand (1566801+a)) 14 0=true)
    {i j k : ℕ} (order : summand i ≤ summand j) (odd : Odd (summand j))
    (h : 613751464385=summand i+summand j+summand k) : k ≤ 1566800 := by
  by_contra! large
  have high := largest_bound h
  let a : Fin 44 := ⟨k-1566801,by omega⟩
  have id : 1566801+(a:ℕ)=k := by dsimp [a]; omega
  have row := tab a
  rw [id] at row
  have base := A256587Centers.term_mono (show 1566801 ≤ k by omega)
  change summand 1566801 ≤ summand k at base
  have small : j<16384 := by
    by_contra! hj
    have step := A256587Centers.term_mono hj
    change summand 16384 ≤ summand j at step
    have t : 613751464385 < summand 16384+summand 1566801 := by decide
    omega
  have neg := clear_sound row (Nat.zero_le j) (by norm_num; omega : j<0+2^14)
  have pos := hit_true order odd (show 613751464385-summand k=summand i+summand j by omega)
  rw [pos] at neg
  exact Bool.noConfusion neg

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem computations : ∀ a : Fin 44,
    clearRange (613751464385-summand (1566801+a)) 14 0=true := by decide +kernel

theorem exact_largest_index :
    (∃ i j : ℕ, summand i ≤ summand j ∧ summand j ≤ summand 1566800 ∧ Odd (summand j) ∧
      613751464385=summand i+summand j+summand 1566800) ∧
    (∀ i j k : ℕ, summand i ≤ summand j → Odd (summand j) →
      613751464385=summand i+summand j+summand k → k ≤ 1566800) ∧
    (summand 1566844 ≤ 613751464385 ∧ 613751464385 < summand 1566845) := by
  refine ⟨⟨4765,10778,by decide,by decide,⟨14524702,by decide⟩,by decide⟩,?_,by decide⟩
  exact fun _ _ _ ho hp he => bound_from_table computations ho hp he

#print axioms exact_largest_index

end A256587DepthRecord
