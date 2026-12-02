import PrimeFreeCenters

/-! A prescribed odd prime occurs as the least Goldbach summand at prime-free centers. -/

namespace GoldbachCenters

open Finset

/-- Preserve a prime summand while forcing the smaller complementary candidates and
the entire central window to be composite in a thinner progression. -/
theorem lift_center {p q c M B : ℕ} (hq : q.Prime) (hM : 0<M)
    (hs : p+q=2*c) (hbig : c+B<q) (hc : B+2≤c) (hmod : 2*M<q) :
    ∀ X : ℕ, ∃ n : ℕ, X<n ∧ n ≡ c [MOD M] ∧ p≤n ∧ (2*n-p).Prime ∧
      (∀ r<p, ¬ (2*n-r).Prime) ∧ (∀ z, n-B≤z → z≤n+B → ¬ z.Prime) ∧
      ∀ j, 0<j → j≤B → ¬ (2*n-p-j).Prime ∧ ¬ (2*n-p+j).Prime := by
  let S := (Icc 2 (2*q-1)).erase q
  let L := M*(∏ s ∈ S, s)
  have hq2 := hq.two_le
  have hcop : q.Coprime (2*L) := by
    rw [hq.coprime_iff_not_dvd]
    intro hd
    change q ∣ 2*(M*∏ s ∈ S, s) at hd
    rw [← Nat.mul_assoc] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact (not_le_of_gt hmod) (Nat.le_of_dvd (by positivity) h)
    · obtain ⟨x,hx,hxq⟩ := hq.prime.exists_mem_finset_dvd h
      obtain ⟨hne,hi⟩ := mem_erase.mp hx
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
      obtain ⟨k,hk⟩ := hxq
      rcases k with _|k
      · simp at hk; omega
      rcases k with _|k
      · simp at hk; omega
      · have hlo2 : q*2 ≤ q*(k+1+1) := Nat.mul_le_mul_left q (by omega)
        omega
  have hL : 0<L := Nat.mul_pos hM (Finset.prod_pos (fun x hx => by
    have := (mem_Icc.mp (mem_erase.mp hx).2).1
    omega))
  intro X
  obtain ⟨s,hsX,hsp,hsq⟩ := Nat.forall_exists_prime_gt_and_modEq (2*X+p+q) (by positivity) hcop
  obtain ⟨k,hk⟩ := hsq.symm.dvd'
  have hsk : s=q+2*(L*k) := by rw [← Nat.mul_assoc]; omega
  let n := c+L*k
  have hn : 2*n=p+s := by dsimp [n]; omega
  have hkpos : 0<L*k := by omega
  have blocks (y j : ℕ) (hy : 2≤y) (hy' : y<2*q) (hyq : y≠q) (hj : 0<L*j) :
      ¬ (y+L*j).Prime := by
    have hm : y∈S := mem_erase.mpr ⟨hyq,mem_Icc.mpr ⟨hy,by omega⟩⟩
    have hd : y ∣ L := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hm) M
    intro hp
    have he := (Nat.dvd_prime_two_le hp hy).mp (dvd_add (dvd_refl y) (dvd_mul_of_dvd_left hd j))
    omega
  refine ⟨n,by omega,Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (Nat.dvd_mul_right M _) _),
    by omega,by rwa [show 2*n-p=s by omega],?_,?_,?_⟩
  · intro r hr
    have he : 2*n-r=(p+q-r)+L*(k+k) := by rw [Nat.mul_add L k k]; omega
    rw [he]
    apply blocks <;> omega
  · intro z hlo hhi
    have hy : z=(z-L*k)+L*k := by dsimp [n] at hlo; omega
    rw [hy]
    apply blocks <;> dsimp [n] at * <;> omega

  · intro j hj hjB
    have hdouble : L*(k+k)=2*(L*k) := by rw [Nat.mul_add]; omega
    have hpos : 0<L*(k+k) := by omega
    constructor
    · rw [show 2*n-p-j=(q-j)+L*(k+k) by omega]
      apply blocks <;> omega
    · rw [show 2*n-p+j=(q+j)+L*(k+k) by omega]
      apply blocks <;> omega

/-- Compatibility is expressed by a unit residue for the other prime modulo twice the
center modulus. This includes every odd prime when the modulus is one. -/
theorem prescribed_least_prime {p M a v : ℕ} (hp : p.Prime) (hM : 0<M)
    (hv : v.Coprime (2*M)) (hres : p+v ≡ 2*a [MOD 2*M]) (B X : ℕ) :
    ∃ n : ℕ, X<n ∧ n ≡ a [MOD M] ∧ p.Prime ∧ p≤n ∧ (2*n-p).Prime ∧
      (∀ r<p, ¬ (2*n-r).Prime) ∧ (∀ z, n-B≤z → z≤n+B → ¬ z.Prime) ∧
      ∀ j, 0<j → j≤B → ¬ (2*n-p-j).Prime ∧ ¬ (2*n-p+j).Prime := by
  obtain ⟨q,hmax,hq,hv'⟩ := Nat.forall_exists_prime_gt_and_modEq (2*(B+a+M+2)+p) (by positivity) hv
  have he : 2*a ≡ p+q [MOD 2*M] := ((Nat.ModEq.refl p |>.add hv').trans hres).symm
  obtain ⟨k,hk⟩ := he.dvd'
  let c := a+M*k
  have hs : p+q=2*c := by dsimp [c]; rw [Nat.mul_add,← Nat.mul_assoc]; omega
  obtain ⟨n,hn,hnc,hr⟩ := lift_center hq hM hs (show c+B<q by omega)
    (show B+2≤c by omega) (show 2*M<q by omega) X
  exact ⟨n,hn,hnc.trans (Nat.add_modEq_left_iff.mpr (Nat.dvd_mul_right M k)),hp,hr⟩

/-- Every odd prime is the least summand of infinitely many even numbers, including
centers whose prescribed central neighborhoods contain no primes. -/
theorem every_odd_prime_occurs {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (B X : ℕ) :
    ∃ n : ℕ, X<n ∧ p≤n ∧ (2*n-p).Prime ∧ (∀ r<p, ¬ (2*n-r).Prime) ∧
      ∀ z, n-B≤z → z≤n+B → ¬ z.Prime := by
  have hpar : p%2=1 := hp.eq_two_or_odd.resolve_left hodd
  have hres : p+1 ≡ 2*0 [MOD 2*1] := by
    change (p+1) % 2 = 0
    omega
  obtain ⟨n,hn,_,_,hle,hp2,hsmall,hfree,_⟩ := prescribed_least_prime hp (M:=1) (a:=0) (v:=1)
    (by norm_num) (by norm_num) hres B X
  exact ⟨n,hn,hle,hp2,hsmall,hfree⟩

/-- In every progression the same prime is a new Goldbach summand infinitely often
on passing from 2n to 2n+2. Its size may exceed any specified bound. -/
theorem new_summand_in_every_progression (a M P : ℕ) (hM : 0<M) :
    ∃ p : ℕ, p.Prime ∧ P<p ∧ ∀ X : ℕ, ∃ n : ℕ, X<n ∧ n ≡ a [MOD M] ∧
      p<2*n ∧ ¬ (2*n-p).Prime ∧ (2*n+2-p).Prime := by
  obtain ⟨u,v,hu,hv,hs⟩ := reduced_residues (a+1) (2*M) (by positivity)
  obtain ⟨p,hP,hp,hpu⟩ := Nat.forall_exists_prime_gt_and_modEq P (by positivity) hu
  have hres : p+v ≡ 2*(a+1) [MOD 2*M] := (hpu.add (Nat.ModEq.refl v)).trans hs
  refine ⟨p,hp,hP,?_⟩
  intro X
  obtain ⟨c,hc,hca,_,hpc,hq,_,_,hisolated⟩ :=
    prescribed_least_prime hp hM hv hres 2 (X+p+3)
  let n := c-1
  have he : n+1=c := by dsimp [n]; omega
  have hnclass := Nat.ModEq.add_right_cancel' 1 (show n+1 ≡ a+1 [MOD M] by simpa only [he] using hca)
  have hprev := (hisolated 2 (by omega) le_rfl).1
  refine ⟨n,by omega,hnclass,by omega,?_,?_⟩
  · rwa [show 2*n-p=2*c-p-2 by omega]
  · rwa [show 2*n+2-p=2*c-p by omega]

end GoldbachCenters

#print axioms GoldbachCenters.lift_center
#print axioms GoldbachCenters.prescribed_least_prime

#print axioms GoldbachCenters.every_odd_prime_occurs

#print axioms GoldbachCenters.new_summand_in_every_progression
