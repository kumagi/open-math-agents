import OMAReductions.R_oeis_a256587_R1

/-! For p(z)=8z²-7z, each 2p(z)+3 is an odd permitted summand.
Haensch–Kane, Almost universal ternary sums of polygonal numbers, Theorem 1.1
with m=18, shows that the complementary inputs of H2 form a finite set.
The implication below uses only integer algebra and the parent shell lemmas. -/
-- Credit: @kumagi. The square lifting and shell conversion are from the parent reduction.

namespace OMA.R_oeis_a256587_R1_H1_R1
open OMA.S_oeis_a256587
open OMA.R_oeis_a256587_R1 (floorSquare index_of_mem liftOfMem toShell)

def H1 : Prop := ∀ n : ℕ, 4096 < n → Even n →
  ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ n=r+s+t

def H2 : Prop := let p (z : ℤ) := 8*z^2-7*z
  ∀ m : ℕ, 4096 < 2*m+9 → (¬ ∃ x y z : ℤ, (m:ℤ)=p x+p y+p z) →
  ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ 2*m+9=r+s+t

private lemma polygon_member (z : ℤ) :
    ∃ s ∈ S, (s:ℤ)=2*(8*z^2-7*z)+3 ∧ Odd s := by
  let y := (16*z-7).natAbs
  have hab : ((y:ℕ):ℤ)=|16*z-7| := Int.natCast_natAbs _
  have hsq : ((y^2:ℕ):ℤ)=(16*z-7)^2 := by push_cast; rw [hab,sq_abs]
  have he : ((y^2:ℕ):ℤ)=16*(2*(8*z^2-7*z)+3)+1 := by rw [hsq]; ring
  exact ⟨y^2/16,floorSquare (Or.inl (by omega)),by omega,Nat.odd_iff.mpr (by omega)⟩

private lemma ordered_three {a b c : ℕ} (ha : a∈S ∧ Odd a) (hb : b∈S ∧ Odd b)
    (hc : c∈S ∧ Odd c) :
    ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ a+b+c=r+s+t := by
  by_cases hab : a≤b
  · by_cases hbc : b≤c
    · exact ⟨a,ha.1,b,hb.1,c,hc.1,hb.2,hab,hbc,rfl⟩
    · by_cases hac : a≤c
      · exact ⟨a,ha.1,c,hc.1,b,hb.1,hc.2,hac,by omega,by omega⟩
      · exact ⟨c,hc.1,a,ha.1,b,hb.1,ha.2,by omega,hab,by omega⟩
  · by_cases hac : a≤c
    · exact ⟨b,hb.1,a,ha.1,c,hc.1,ha.2,by omega,hac,by omega⟩
    · by_cases hbc : b≤c
      · exact ⟨b,hb.1,c,hc.1,a,ha.1,hc.2,hbc,by omega,by omega⟩
      · exact ⟨c,hc.1,b,hb.1,a,ha.1,hb.2,by omega,by omega,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a256587_R1.H1 := by
  intro heav hodd n hn _
  have ordered : ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, Odd s ∧ r ≤ s ∧ s ≤ t ∧ n=r+s+t := by
    by_cases h : Even n
    · exact heav n hn h
    · let m := (n-9)/2
      have hnodd := Nat.not_even_iff_odd.mp h
      have hne : 2*m+9=n := by dsimp [m]; have := Nat.odd_iff.mp hnodd; omega
      let p (z : ℤ) := 8*z^2-7*z
      by_cases hex : ∃ x y z : ℤ, (m:ℤ)=p x+p y+p z
      · obtain ⟨x,y,z,hm⟩ := hex
        obtain ⟨a,ha,hae,hao⟩ := polygon_member x
        obtain ⟨b,hb,hbe,hbo⟩ := polygon_member y
        obtain ⟨c,hc,hce,hco⟩ := polygon_member z
        change (a:ℤ)=2*p x+3 at hae
        change (b:ℤ)=2*p y+3 at hbe
        change (c:ℤ)=2*p z+3 at hce
        rw [show n=a+b+c by omega]
        exact ordered_three ⟨ha,hao⟩ ⟨hb,hbo⟩ ⟨hc,hco⟩
      · exact hne ▸ hodd m (by omega) hex
  obtain ⟨r,hr,s,hs,t,ht,ho,hrs,hst,he⟩ := ordered
  obtain ⟨j,rfl⟩ := index_of_mem hs
  obtain ⟨x,p,hp,hx⟩ := liftOfMem hr
  obtain ⟨y,q,hq,hy⟩ := liftOfMem ht
  exact ⟨j,r+t,p,q,ho,by omega,hp,hq,toShell (by omega) (by omega) hx hy (by simp) hrs hst⟩

end OMA.R_oeis_a256587_R1_H1_R1
