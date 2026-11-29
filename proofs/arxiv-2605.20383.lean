import OMAStatements.S_arxiv_2605_20383
import Mathlib

/-!
The period-two obstruction to the finite-coefficient Zariski reading of
Huang–Zhang, arXiv:2605.20383v1, Conjecture 6.1. The matrix-power and
principal-open arguments appear in the same proof to audit the exact target.
-/

open Polynomial

namespace AffineRSObstruction

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
abbrev Coordinates := Fin 2 × Fin 2

private theorem power_root_outside (h : ℂ[X]) (hh : h ≠ 0) (d : ℕ)
    (hd : h.natDegree < d) (a : ℂ) (ha : a ≠ 0) :
    ∃ z : ℂ, z ^ d = a ∧ h.eval z ≠ 0 := by
  classical
  have hd0 : 0 < d := (Nat.zero_le _).trans_lt hd
  let p := (X : ℂ[X]) ^ d - C a
  have hp : p ≠ 0 := X_pow_sub_C_ne_zero hd0 a
  have hpdeg : p.natDegree = d := natDegree_X_pow_sub_C
  have hsep : p.Separable := separable_X_pow_sub_C a (by exact_mod_cast hd0.ne') ha
  have hnum : p.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hpdeg]
  by_contra! bad
  have sub : p.roots.toFinset ⊆ h.roots.toFinset := by
    intro z hz
    have hhroot := (mem_roots hp).mp (Multiset.mem_toFinset.mp hz)
    have he : z ^ d = a := by
      simpa [p, IsRoot, sub_eq_zero] using hhroot
    exact Multiset.mem_toFinset.mpr ((mem_roots hh).mpr (bad z he))
  have hle := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' h))
  omega

private noncomputable def evalMat (p : MvPolynomial Coordinates ℂ) (B : Mat₂) : ℂ :=
  MvPolynomial.eval (fun ij => B ij.1 ij.2) p

private noncomputable def pullback (p : MvPolynomial Coordinates ℂ) (A B : Mat₂) : ℂ[X] :=
  MvPolynomial.eval₂ C (fun ij => C (A ij.1 ij.2) + X * C (B ij.1 ij.2)) p

private theorem pullback_eval (p : MvPolynomial Coordinates ℂ) (A B : Mat₂) (z : ℂ) :
    (pullback p A B).eval z = evalMat p (A + z • B) := by
  unfold pullback evalMat
  rw [MvPolynomial.polynomial_eval_eval₂]
  have he : (evalRingHom z).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by ext x; simp
  simp only [he, eval_add, eval_C, eval_mul, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

private def tr₂ {R : Type*} [Add R] (A : Matrix (Fin 2) (Fin 2) R) : R := A 0 0 + A 1 1
private def det₂ {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) : R :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0
private def disc₂ {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) : R :=
  (A 0 0 - A 1 1)^2 + 4 * A 0 1 * A 1 0

private theorem exists_regular (p : MvPolynomial Coordinates ℂ) {A : Mat₂} (hA : evalMat p A ≠ 0) :
    ∃ B : Mat₂, evalMat p B ≠ 0 ∧ det₂ B ≠ 0 ∧ disc₂ B ≠ 0 ∧ B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
  classical
  let G : Mat₂ := !![1, 1; 1, 2]
  let M (z : ℂ) := A + z • (G - A)
  let L : Matrix (Fin 2) (Fin 2) ℂ[X] := fun i j => C (A i j) + X * C ((G - A) i j)
  let p₀ := pullback p A (G-A)
  let p₁ := det₂ L * disc₂ L * L 0 1 * L 1 0
  have evalL (z : ℂ) (i j : Fin 2) : (L i j).eval z = M z i j := by simp [L, M, smul_eq_mul]
  have eval₀ (z : ℂ) : p₀.eval z = evalMat p (M z) := pullback_eval _ _ _ _
  have eval₁ (z : ℂ) : p₁.eval z = det₂ (M z) * disc₂ (M z) * M z 0 1 * M z 1 0 := by
    simp only [p₁, det₂, disc₂, eval_mul, eval_sub, eval_pow, eval_add, eval_ofNat, evalL]
  have hp₀ : p₀ ≠ 0 := by
    have h : p₀.eval 0 ≠ 0 := by simpa only [eval₀, M, zero_smul, add_zero] using hA
    intro hz
    exact h (by simp [hz])
  have hp₁ : p₁ ≠ 0 := by
    have hM : M 1 = G := by simp [M]
    have h : p₁.eval 1 ≠ 0 := by
      rw [eval₁, hM]
      norm_num [G, det₂, disc₂, Matrix.cons_val_zero, Matrix.cons_val_succ]
    intro hz
    exact h (by simp [hz])
  let F := p₀ * p₁
  have hF : F ≠ 0 := mul_ne_zero hp₀ hp₁
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (F.roots.toFinset)
  have hz' : F.eval z ≠ 0 := fun h => hz (Multiset.mem_toFinset.mpr ((mem_roots hF).mpr h))
  simp only [F, eval_mul, eval₀, eval₁, mul_ne_zero_iff] at hz'
  exact ⟨M z, hz'.1, hz'.2.1.1.1, hz'.2.1.1.2, hz'.2.1.2, hz'.2.2⟩

private theorem char_identity (B : Mat₂) : B*B = (tr₂ B) • B - (det₂ B) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, tr₂, det₂, smul_eq_mul] <;> ring

private theorem spectral (B : Mat₂) (hdet : det₂ B ≠ 0) (hdisc : disc₂ B ≠ 0)
    (hb : B 0 1 ≠ 0) (hc : B 1 0 ≠ 0) :
    ∃ lam mu : ℂ, mu ≠ 0 ∧ ∃ E : Mat₂, E * E = E ∧ E 1 1 ≠ 0 ∧ 1 - E 1 1 ≠ 0 ∧
      lam • E + mu • (1 - E) = B := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (disc₂ B) (show 0 < 2 by decide)
  have hs0 : s ≠ 0 := by intro h; exact hdisc (by simpa [h] using hs.symm)
  let lam := (tr₂ B + s) / 2
  let mu := (tr₂ B - s) / 2
  have hdiff : lam - mu = s := by dsimp [lam, mu]; ring
  have hd : lam - mu ≠ 0 := hdiff ▸ hs0
  have hsum : lam + mu = tr₂ B := by dsimp [lam, mu]; ring
  have hprod : lam * mu = det₂ B := by
    dsimp [lam, mu, tr₂, det₂]
    dsimp [disc₂] at hs
    linear_combination -(1 / 4 : ℂ) * hs
  have hmu : mu ≠ 0 := fun h => hdet (by simpa [h] using hprod.symm)
  let D := B - mu • (1 : Mat₂)
  let E := (lam-mu)⁻¹ • D
  have hD : D * D = (lam-mu) • D := calc
    D*D = B*B - mu • B - mu • B + (mu*mu) • 1 := by
      simp only [D, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    _ = (lam-mu) • D := by
      rw [char_identity, ← hsum, ← hprod]
      dsimp [D]
      module
  have hE : E*E = E := calc
    E*E = ((lam-mu)⁻¹ * (lam-mu)⁻¹) • (D*D) := by
      simp only [E, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = E := by
      rw [hD, smul_smul]
      dsimp [E]
      congr 1
      rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have hDb : D 0 1 = B 0 1 := by simp [D]
  have hDc : D 1 0 = B 1 0 := by simp [D]
  have heb : E 0 1 ≠ 0 := by change (lam-mu)⁻¹ * D 0 1 ≠ 0; rw [hDb]; exact mul_ne_zero (inv_ne_zero hd) hb
  have hec : E 1 0 ≠ 0 := by change (lam-mu)⁻¹ * D 1 0 ≠ 0; rw [hDc]; exact mul_ne_zero (inv_ne_zero hd) hc
  have hprodE : E 1 1 * (1-E 1 1) = E 1 0 * E 0 1 := by
    have h := congrArg (fun m : Mat₂ => m 1 1) hE
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination -h
  have cprod : E 1 1 * (1-E 1 1) ≠ 0 := by rw [hprodE]; exact mul_ne_zero hec heb
  have hD' : (lam-mu) • E = D := by dsimp [E]; rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
  refine ⟨lam, mu, hmu, E, hE, (mul_ne_zero_iff.mp cprod).1, (mul_ne_zero_iff.mp cprod).2, ?_⟩
  calc
    _ = (lam-mu) • E + mu • 1 := by module
    _ = _ := by rw [hD']; exact sub_add_cancel B _

private theorem spectral_pow {E : Mat₂} (hE : E * E = E) (z mu : ℂ) (d : ℕ) :
    (z • E + mu • (1-E))^d = z^d • E + mu^d • (1-E) := by
  have hEF : E*(1-E)=0 := by rw [mul_sub, mul_one, hE, sub_self]
  have hFE : (1-E)*E=0 := by rw [sub_mul, one_mul, hE, sub_self]
  have hF : (1-E)*(1-E) = 1-E := by rw [sub_mul, one_mul, hEF, sub_zero]
  induction d with
  | zero => simp only [pow_zero, one_smul]; abel
  | succ d ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hE, hF, hEF, hFE, smul_zero,
      add_zero, zero_add, pow_succ]
    simp only [mul_comm z, mul_comm mu]

/-- Some positive power has zero bottom-right entry on every nonempty principal
open in the space of complex two-by-two matrices. -/
theorem power_zero_in_every_principal_open (p : MvPolynomial Coordinates ℂ)
    (hp : ∃ B : Mat₂, MvPolynomial.eval (fun ij => B ij.1 ij.2) p ≠ 0) :
    ∃ B : Mat₂, MvPolynomial.eval (fun ij => B ij.1 ij.2) p ≠ 0 ∧
      ∃ d : ℕ, 0 < d ∧ (B^d) 1 1 = 0 := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB,hdet,hdisc,hb,hc⟩ := exists_regular p hA
  obtain ⟨lam, mu, hmu, E, hE, hc0, hc1, hBE⟩ := spectral B hdet hdisc hb hc
  let c := E 1 1
  let H := pullback p (mu • (1-E)) E
  have hlam : H.eval lam ≠ 0 := by
    change (pullback p (mu • (1 - E)) E).eval lam ≠ 0
    rw [pullback_eval, add_comm, hBE]
    exact hB
  have hH : H ≠ 0 := fun h => hlam (by simp [h])
  let d := H.natDegree + 1
  let a := -(1-c) * mu^d / c
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc1) (pow_ne_zero d hmu)) hc0
  obtain ⟨z, hz, hz'⟩ := power_root_outside H hH d (Nat.lt_succ_self _) a ha
  refine ⟨z • E + mu • (1-E), ?_, d, Nat.succ_pos _, ?_⟩
  · rw [show MvPolynomial.eval (fun ij => (z • E + mu • (1-E)) ij.1 ij.2) p =
          evalMat p (z • E + mu • (1-E)) from rfl, add_comm, ← pullback_eval]
    exact hz'
  · rw [spectral_pow hE]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply_eq]
    change z ^ d * c + mu ^ d * (1-c) = 0
    rw [hz]
    dsimp [a]
    field_simp [show c ≠ 0 from hc0]; ring

end AffineRSObstruction

namespace AffineRSObstruction

open Finset

/-- Both slots occur at interior levels. Only slot 1 occurs at the endpoints. -/
abbrev WindowSlot (d : ℕ) := {p : Fin (d+1) × Fin 2 //
  (p.1.val = 0 ∨ p.1.val = d) → p.2 = 1}

def level {d : ℕ} (p : WindowSlot d) : ℕ := p.val.1.val
def slot {d : ℕ} (p : WindowSlot d) : Fin 2 := p.val.2

private theorem level_le {d : ℕ} (p : WindowSlot d) : level p ≤ d := Nat.le_of_lt_succ p.val.1.isLt

/-- The `s`th block records maps down exactly `s` levels. -/
def windowMatrix {R : Type*} [Semiring R] (d : ℕ) (B : ℕ → Matrix (Fin 2) (Fin 2) R) :
    Matrix (WindowSlot d) (WindowSlot d) R :=
  fun a b => if level a < level b then B (level b - level a) (slot a) (slot b) else 0

private theorem power_no_short_jump {R : Type*} [Semiring R] {d : ℕ}
    (B : ℕ → Matrix (Fin 2) (Fin 2) R) (k : ℕ) (a b : WindowSlot d)
    (h : level b < level a + k) : (windowMatrix d B ^ k) a b = 0 := by
  classical
  induction k generalizing a b with
  | zero =>
    have hne : a ≠ b := by intro h'; subst b; omega
    simp [hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : level x < level a + k
    · rw [ih a x hx, zero_mul]
    · have hl : ¬level x < level b := by omega
      simp [windowMatrix, hl]

private theorem power_exact_jump {R : Type*} [Semiring R] {d : ℕ}
    (B : ℕ → Matrix (Fin 2) (Fin 2) R) (k : ℕ) (hk : 0 < k) (a b : WindowSlot d)
    (h : level b = level a + k) :
    (windowMatrix d B ^ k) a b = ((B 1) ^ k) (slot a) (slot b) := by
  classical
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      have hl : level a < level b := by omega
      have hd : level b - level a = 1 := by omega
      simp [windowMatrix, hl, hd]
    have hk' : 0 < k := Nat.pos_of_ne_zero h0
    let mid := level a + k
    have hm0 : 0 < mid := by dsimp [mid]; omega
    have hmd : mid < d := by have := level_le b; dsimp [mid]; omega
    let M := (univ : Finset (WindowSlot d)).filter (fun x => level x = mid)
    have hterm {x : WindowSlot d} (hx : x ∈ M) : level x = mid := (mem_filter.mp hx).2
    let atSlot (s : Fin 2) : WindowSlot d :=
      ⟨(⟨mid, by omega⟩, s), fun h => False.elim (by
        change mid = 0 ∨ mid = d at h
        omega)⟩
    have hAt (s : Fin 2) : atSlot s ∈ M := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
    calc
      _ = ∑ x ∈ M, (windowMatrix d B ^ k) a x * windowMatrix d B x b := by
        apply (Finset.sum_subset (filter_subset _ _) ?_).symm
        intro x _ hx
        by_cases hlow : level x < mid
        · rw [power_no_short_jump B k a x hlow, zero_mul]
        · have hne : level x ≠ mid := fun he => hx (mem_filter.mpr ⟨mem_univ _, he⟩)
          have hhigh : ¬level x < level b := by dsimp [mid] at *; omega
          simp [windowMatrix, hhigh]
      _ = _ := by
        refine Finset.sum_bij (fun x _ => slot x) (by intro x _; exact mem_univ _) ?_ ?_ ?_
        · intro x hx y hy he
          apply Subtype.ext
          exact Prod.ext (Fin.ext ((hterm hx).trans (hterm hy).symm)) he
        · intro s _
          exact ⟨atSlot s, hAt s, rfl⟩
        · intro x hx
          have hxmid := hterm hx
          have hgeb : level x < level b := by dsimp [mid] at hxmid; omega
          have hdiff : level b - level x = 1 := by dsimp [mid] at hxmid; omega
          rw [ih hk' a x hxmid, windowMatrix, if_pos hgeb, hdiff]

/-- At the maximal number of level drops, a zero entry in the leading block
power forces the entire quotient power to vanish. -/
theorem window_power_zero {R : Type*} [Semiring R] {d : ℕ} (hd : 0 < d)
    (B : ℕ → Matrix (Fin 2) (Fin 2) R) (h : ((B 1)^d) 1 1 = 0) :
    (windowMatrix d B)^d = 0 := by
  ext a b
  change (windowMatrix d B ^ d) a b = 0
  by_cases hsmall : level b < level a + d
  · exact power_no_short_jump B d a b hsmall
  have hale := level_le a
  have hble := level_le b
  have ha : level a = 0 := by omega
  have hb : level b = d := by omega
  have hsa : slot a = 1 := a.property (Or.inl ha)
  have hsb : slot b = 1 := b.property (Or.inr hb)
  rw [power_exact_jump B d hd a b (by omega), hsa, hsb, h]

end AffineRSObstruction

namespace AffineRSObstruction

open OMA.S_arxiv_2605_20383
open Finset

private def swapIndex (k : ℤ) : ℤ := if k % 2 = 0 then k - 1 else k + 1

private theorem swap_involutive : Function.Involutive swapIndex := by
  intro k
  unfold swapIndex
  split_ifs <;> omega

private def swap : AffinePermutation 2 where
  perm := ⟨swapIndex, swapIndex, swap_involutive, swap_involutive⟩
  periodic k := by
    change swapIndex (k + 2) = swapIndex k + 2
    unfold swapIndex
    split_ifs <;> omega

private theorem swap_bound : displacementBound swap = 2 := by decide

private def qIndex (q : ℤ) (s : Fin 2) : ℤ := 2*q+1+s.val
private def qLevel (k : ℤ) : ℤ := (k-1)/2
private def qSlot (k : ℤ) : Fin 2 := if k % 2 = 0 then 1 else 0

private theorem qLevel_qIndex (q : ℤ) (s : Fin 2) : qLevel (qIndex q s) = q := by
  have := s.isLt
  unfold qLevel qIndex
  omega

private theorem qSlot_qIndex (q : ℤ) (s : Fin 2) : qSlot (qIndex q s) = s := by
  fin_cases s
  · have h : qIndex q 0 % 2 ≠ 0 := by unfold qIndex; omega
    exact if_neg h
  · have h : qIndex q 1 % 2 = 0 := by unfold qIndex; omega
    exact if_pos h

private theorem qIndex_recover (k : ℤ) : qIndex (qLevel k) (qSlot k) = k := by
  unfold qIndex qLevel qSlot
  split_ifs <;> simp <;> omega

private theorem swap_qIndex (q : ℤ) (s : Fin 2) : swap.perm (qIndex q s) = 2*q+2-s.val := by
  change swapIndex (qIndex q s) = _
  have := s.isLt
  unfold swapIndex qIndex
  split_ifs <;> omega

private theorem swap_orders (a b : ℤ) :
    (a < b ∧ swap.perm a < swap.perm b) ↔ qLevel a < qLevel b := by
  obtain ⟨q, s, rfl⟩ : ∃ q s, qIndex q s = a := ⟨qLevel a, qSlot a, qIndex_recover a⟩
  obtain ⟨r, t, rfl⟩ : ∃ r t, qIndex r t = b := ⟨qLevel b, qSlot b, qIndex_recover b⟩
  have hs := s.isLt
  have ht := t.isLt
  rw [qLevel_qIndex, qLevel_qIndex, swap_qIndex, swap_qIndex]
  unfold qIndex
  omega

private theorem mem_quotient (d : ℕ) (k : ℤ) :
    k ∈ quotientIndices swap (2 * (d : ℤ) + 1) 1 ↔ 2 ≤ k ∧ swap.perm k ≤ 2 * (d : ℤ) + 1 := by
  have hdis : k-1 ≤ swap.perm k := by
    change k-1 ≤ swapIndex k
    unfold swapIndex
    split_ifs <;> omega
  simp only [quotientIndices, swap_bound, mem_filter, mem_Icc]
  omega

private def slot_to_quotient (d : ℕ) (a : WindowSlot d) :
    quotientIndices swap (2 * (d : ℤ) + 1) 1 := by
  refine ⟨qIndex (level a) (slot a), (mem_quotient d _).mpr ?_⟩
  have hle := level_le a
  constructor
  · by_cases h : level a = 0
    · have h' : slot a = 1 := a.property (Or.inl h)
      simp [qIndex, h, h']
    · unfold qIndex
      omega
  · rw [swap_qIndex]
    by_cases h : level a = d
    · have h' : slot a = 1 := a.property (Or.inr h)
      rw [h, h']
      simp; omega
    · omega

private theorem slot_to_quotient_bijective (d : ℕ) : Function.Bijective (slot_to_quotient d) := by
  constructor
  · intro a b h
    have hv := congrArg Subtype.val h
    change qIndex (level a) (slot a) = qIndex (level b) (slot b) at hv
    have h1 := congrArg qLevel hv
    have h2 := congrArg qSlot hv
    rw [qLevel_qIndex, qLevel_qIndex] at h1
    rw [qSlot_qIndex, qSlot_qIndex] at h2
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by exact_mod_cast h1)) h2
  · intro a
    have h := (mem_quotient d a.val).mp a.property
    let q := qLevel a.val
    let s := qSlot a.val
    have key : qIndex q s = a.val := qIndex_recover _
    have hs := s.isLt
    rw [← key, swap_qIndex] at h
    have hq0 : 0 ≤ q := by unfold qIndex at h; omega
    have hqd : q ≤ d := by omega
    have hc : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    let x : WindowSlot d := ⟨(⟨q.toNat, by omega⟩, s), fun ht => by
      change q.toNat = 0 ∨ q.toNat = d at ht
      have he : s.val = 1 := by
        rcases ht with h0 | hD
        · unfold qIndex at h
          omega
        · omega
      exact Fin.ext he⟩
    refine ⟨x, Subtype.ext ?_⟩
    change qIndex (q.toNat : ℤ) s = a.val
    rwa [hc]

private noncomputable def slotEquiv (d : ℕ) : WindowSlot d ≃ quotientIndices swap (2*(d : ℤ)+1) 1 :=
  Equiv.ofBijective (slot_to_quotient d) (slot_to_quotient_bijective d)

private def coefficients (η : CommonRadical swap) (s : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => η.entry (qIndex 0 a) (qIndex s b)

private theorem periodic_shift (η : CommonRadical swap) (k : ℕ) (a b : ℤ) :
    η.entry (a + 2*(k : ℤ)) (b + 2*(k : ℤ)) = η.entry a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    convert (η.periodic (a+2*(k : ℤ)) (b+2*(k : ℤ))).trans ih using 2 <;> push_cast <;> omega

private theorem matrix_identification (η : CommonRadical swap) (d : ℕ) :
    Matrix.reindexAlgEquiv ℂ ℂ (slotEquiv d).symm (quotientMatrix η (2*(d : ℤ)+1) 1) =
      windowMatrix d (coefficients η) := by
  ext a b
  change η.entry (qIndex (level a) (slot a)) (qIndex (level b) (slot b)) =
      (if level a < level b then _ else 0)
  split_ifs with h
  · change _ = η.entry (qIndex 0 (slot a)) (qIndex ((level b - level a : ℕ) : ℤ) (slot b))
    convert periodic_shift η (level a) (qIndex 0 (slot a)) (qIndex ((level b-level a : ℕ) : ℤ) (slot b))
      using 2 <;> unfold qIndex <;> omega
  · apply η.supported
    rw [swap_orders, qLevel_qIndex, qLevel_qIndex]
    exact_mod_cast h

private theorem quotient_power_zero (η : CommonRadical swap) {d : ℕ} (hd : 0 < d)
    (h : (coefficients η 1 ^ d) 1 1 = 0) : (quotientMatrix η (2*(d : ℤ)+1) 1)^d = 0 := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ (slotEquiv d).symm).injective
  rw [map_pow, map_zero, matrix_identification]
  exact window_power_zero hd _ h

private def prefixIndices : ℕ → List ℤ
  | 0 => [2]
  | m + 1 => prefixIndices m ++ [2*(m : ℤ)+3, 2*(m : ℤ)+4]

private theorem mem_prefix (m : ℕ) (k : ℤ) : k ∈ prefixIndices m ↔ 2 ≤ k ∧ k ≤ 2*(m : ℤ)+2 := by
  induction m with
  | zero => simp [prefixIndices]; omega
  | succ m ih => simp only [prefixIndices, List.mem_append, ih, List.mem_cons, List.not_mem_nil,
      or_false, Nat.cast_succ]; omega

private theorem sorted_prefix (m : ℕ) : (prefixIndices m).Pairwise (· < ·) := by
  induction m with
  | zero => simp [prefixIndices]
  | succ m ih =>
    apply List.pairwise_append.mpr
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    have ha' := (mem_prefix m a).mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega

private theorem sorted_indices (m : ℕ) :
    (quotientIndices swap (2 * ((m + 1 : ℕ) : ℤ) + 1) 1).sort (· ≤ ·) =
      prefixIndices m ++ [2*(m : ℤ)+4] := by
  let s := quotientIndices swap (2 * ((m + 1 : ℕ) : ℤ) + 1) 1
  let l := prefixIndices m ++ [2*(m : ℤ)+4]
  have hsorted : l.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨sorted_prefix m, by simp, ?_⟩
    intro a ha b hb
    have ha' := (mem_prefix m a).mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  have same (k : ℤ) : k ∈ s ↔ k ∈ l := by
    rw [show k ∈ s ↔ 2 ≤ k ∧ swap.perm k ≤ 2 * ((m + 1 : ℕ) : ℤ) + 1 from mem_quotient _ _]
    change (2 ≤ k ∧ swapIndex k ≤ 2 * ((m + 1 : ℕ) : ℤ) + 1) ↔ _
    simp only [l, List.mem_append, mem_prefix, List.mem_cons, List.not_mem_nil, or_false, Nat.cast_succ]
    unfold swapIndex
    split_ifs <;> omega
  have hperm : (s.sort (· ≤ ·)).Perm l :=
    (List.perm_ext_iff_of_nodup (sort_nodup _ _) (hsorted.imp fun h => h.ne)).mpr
      fun k => (mem_sort _).trans (same k)
  exact hperm.eq_of_pairwise' (pairwise_sort _ _) (hsorted.imp fun h => h.le)

private theorem swap_odd (m : ℕ) : swap.perm (2*(m : ℤ)+3) = 2*(m : ℤ)+4 := by
  change swapIndex (2*(m : ℤ)+3) = _
  unfold swapIndex
  split_ifs <;> omega

private theorem swap_even (m : ℕ) : swap.perm (2*(m : ℤ)+4) = 2*(m : ℤ)+3 := by
  change swapIndex (2*(m : ℤ)+4) = _
  unfold swapIndex
  split_ifs <;> omega

private def prefixWord (m : ℕ) : List ℤ := (prefixIndices m).map swap.perm

private theorem bump_above (row : List ℤ) (x : ℤ) (h : ∀ a ∈ row, a ≤ x) :
    bumpRow x row = (row ++ [x], none) := by
  induction row with
  | nil => rfl
  | cons a rest ih =>
    have ha : ¬x < a := not_lt_of_ge (h a (by simp))
    have hr : ∀ y ∈ rest, y ≤ x := fun y hy => h y (by simp [hy])
    simp only [bumpRow, if_neg ha, ih hr, List.cons_append]

private theorem bump_last (row : List ℤ) (x y : ℤ) (hxy : x < y) (h : ∀ a ∈ row, a ≤ x) :
    bumpRow x (row ++ [y]) = (row ++ [x], some y) := by
  induction row with
  | nil => simp [bumpRow, hxy]
  | cons a rest ih =>
    have ha : ¬x < a := not_lt_of_ge (h a (by simp))
    have hr : ∀ z ∈ rest, z ≤ x := fun z hz => h z (by simp [hz])
    simp only [List.cons_append, bumpRow, if_neg ha, ih hr]

private theorem fold_prefix (m : ℕ) : ∃ row tail,
    (prefixWord m).foldl rowInsert [] = row :: tail ∧
    row.length = m+1 ∧ (∀ a ∈ row, a ≤ 2*(m : ℤ)+1) := by
  induction m with
  | zero =>
    exact ⟨[1], [], by decide, by decide, by simp⟩
  | succ m ih =>
    obtain ⟨row, tail, htab, hlen, hrow⟩ := ih
    have hword : prefixWord (m+1) = prefixWord m ++ [2*(m : ℤ)+4, 2*(m : ℤ)+3] := by
      simp only [prefixWord, prefixIndices, List.map_append, List.map_cons, List.map_nil, swap_odd, swap_even]
    have habove : ∀ a ∈ row, a ≤ 2*(m : ℤ)+4 := fun a ha => by have := hrow a ha; omega
    have hdown : ∀ a ∈ row, a ≤ 2*(m : ℤ)+3 := fun a ha => by have := hrow a ha; omega
    refine ⟨row ++ [2*(m : ℤ)+3], rowInsert tail (2*(m : ℤ)+4), ?_, by simp [hlen], ?_⟩
    · simp only [hword, List.foldl_append, htab, List.foldl_cons, List.foldl_nil]
      rw [rowInsert, bump_above row _ habove, rowInsert, bump_last row _ _ (by omega) hdown]
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h
      · have := hrow a h
        push_cast
        omega
      · rw [h]
        push_cast
        omega

private theorem positive_requested_rank (d : ℕ) (hd : 0 < d) :
    0 < ((growthPartition swap (2*(d : ℤ)+1) 1).map (fun row => row - d)).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨row, tail, htab, hlen, hrow⟩ := fold_prefix m
  have habove : ∀ a ∈ row, a ≤ 2*(m : ℤ)+3 := fun a ha => by have := hrow a ha; omega
  have hword : ((quotientIndices swap (2 * ((m + 1 : ℕ) : ℤ) + 1) 1).sort (· ≤ ·)).map swap.perm =
      prefixWord m ++ [2 * (m : ℤ) + 3] := by
    simp only [sorted_indices, List.map_append, List.map_cons, List.map_nil, prefixWord, swap_even]
  simp only [growthPartition, hword, List.foldl_append, htab, List.foldl_cons, List.foldl_nil]
  rw [rowInsert, bump_above row _ habove]
  simp [hlen]

private theorem contains_principal {U : Set (CommonRadical swap)}
    (hU : @IsOpen _ (coefficientZariski swap) U) {η : CommonRadical swap} (hη : η ∈ U) :
    ∃ p : MvPolynomial (ℤ × ℤ) ℂ,
      MvPolynomial.eval (fun ab => η.entry ab.1 ab.2) p ≠ 0 ∧
        ∀ ζ : CommonRadical swap, MvPolynomial.eval (fun ab => ζ.entry ab.1 ab.2) p ≠ 0 → ζ ∈ U := by
  let : TopologicalSpace (CommonRadical swap) := coefficientZariski swap
  let family : Set (Set (CommonRadical swap)) := {s | ∃ p : MvPolynomial (ℤ × ℤ) ℂ,
    s = {r | MvPolynomial.eval (fun ab => r.entry ab.1 ab.2) p ≠ 0}}
  have hb : TopologicalSpace.IsTopologicalBasis (insert Set.univ family) := by
    apply TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter rfl
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    refine ⟨p*q, ?_⟩
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff]
  obtain ⟨V, hV, hην, hsub⟩ := hb.exists_subset_of_mem_open hη hU
  rcases Set.mem_insert_iff.mp hV with rfl | ⟨p, rfl⟩
  · exact ⟨1, by simp, fun ζ _ => hsub (Set.mem_univ ζ)⟩
  · exact ⟨p, hην, fun ζ hz => hsub hz⟩

private theorem periodic_shift_int (η : CommonRadical swap) (q a b : ℤ) :
    η.entry (a + 2*q) (b + 2*q) = η.entry a b := by
  by_cases hq : 0 ≤ q
  · simpa only [Int.toNat_of_nonneg hq] using periodic_shift η q.toNat a b
  · have he : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    have h := periodic_shift η (-q).toNat (a+2*q) (b+2*q)
    rw [he, show a+2*q+2*(-q)=a by ring, show b+2*q+2*(-q)=b by ring] at h
    exact h.symm

private theorem entry_of_one_jump (η : CommonRadical swap) (a b : ℤ)
    (h : qLevel b = qLevel a + 1) :
    η.entry a b = coefficients η 1 (qSlot a) (qSlot b) := by
  have ha : a = qIndex 0 (qSlot a) + 2 * qLevel a := by
    have hr := qIndex_recover a
    unfold qIndex at *
    omega
  have hb : b = qIndex 1 (qSlot b) + 2 * qLevel a := by
    have hr := qIndex_recover b
    unfold qIndex at *
    omega
  exact (congrArg₂ η.entry ha hb).trans (periodic_shift_int η (qLevel a) _ _)

private def withLeading (η : CommonRadical swap) (B : Mat₂) : CommonRadical swap where
  entry a b := if qLevel b = qLevel a + 1 then B (qSlot a) (qSlot b) else η.entry a b
  periodic a b := by
    have hLevel (k : ℤ) : qLevel (k+2) = qLevel k + 1 := by unfold qLevel; omega
    have hSlot (k : ℤ) : qSlot (k+2) = qSlot k := by unfold qSlot; split_ifs <;> omega
    have heq : (qLevel (b+2) = qLevel (a+2)+1) ↔ qLevel b = qLevel a+1 := by
      rw [hLevel, hLevel]
      omega
    change (if qLevel (b+2) = qLevel (a+2)+1 then _ else η.entry (a+2) (b+2)) =
      (if qLevel b = qLevel a+1 then _ else η.entry a b)
    by_cases h : qLevel b = qLevel a + 1
    · exact (if_pos (heq.mpr h)).trans
        ((congrArg₂ (fun i j : Fin 2 => B i j) (hSlot a) (hSlot b)).trans (if_pos h).symm)
    · exact (if_neg (fun h' => h (heq.mp h'))).trans
        ((η.periodic a b).trans (if_neg h).symm)
  supported a b h := by
    have hn : ¬qLevel b = qLevel a + 1 := fun he => h ((swap_orders _ _).mpr (by omega))
    rw [if_neg hn]
    exact η.supported _ _ h

private theorem leading_replaced (η : CommonRadical swap) (B : Mat₂) :
    coefficients (withLeading η B) 1 = B := by
  ext a b
  simp [coefficients, withLeading, qLevel_qIndex, qSlot_qIndex]

private theorem leading_unchanged_entry (η : CommonRadical swap) (a b : ℤ) :
    (withLeading η (coefficients η 1)).entry a b = η.entry a b := by
  change (if qLevel b = qLevel a+1 then _ else _) = _
  split_ifs with he
  · exact (entry_of_one_jump η a b he).symm
  · rfl

private noncomputable def coefficientVariable (η : CommonRadical swap) (ab : ℤ × ℤ) :
    MvPolynomial Coordinates ℂ :=
  if qLevel ab.2 = qLevel ab.1 + 1 then MvPolynomial.X (qSlot ab.1, qSlot ab.2)
  else MvPolynomial.C (η.entry ab.1 ab.2)

private theorem evaluate_replacement (η : CommonRadical swap) (B : Mat₂) (p : MvPolynomial (ℤ × ℤ) ℂ) :
    MvPolynomial.eval (fun ij => B ij.1 ij.2) (MvPolynomial.bind₁ (coefficientVariable η) p) =
      MvPolynomial.eval (fun ab => (withLeading η B).entry ab.1 ab.2) p := by
  have he : (fun ab : ℤ × ℤ => MvPolynomial.eval (fun ij => B ij.1 ij.2) (coefficientVariable η ab)) =
      (fun ab => (withLeading η B).entry ab.1 ab.2) := by
    funext ab
    dsimp [coefficientVariable, withLeading]
    split_ifs <;> simp
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval _ p = MvPolynomial.eval _ p
  exact congrArg (fun g => MvPolynomial.eval g p) he

end AffineRSObstruction

open OMA.S_arxiv_2605_20383 AffineRSObstruction in
/-- The coefficient-Zariski version of Conjecture 6.1 is false. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_20383.main) := by
  intro h
  obtain ⟨U, ⟨η, hη⟩, hU, hall⟩ := h 2 (by decide) swap
  obtain ⟨p, hp, hsub⟩ := contains_principal hU hη
  let f := MvPolynomial.bind₁ (coefficientVariable η) p
  have hinit : ∃ B : Mat₂, MvPolynomial.eval (fun ij => B ij.1 ij.2) f ≠ 0 := by
    refine ⟨coefficients η 1, ?_⟩
    change MvPolynomial.eval _ (MvPolynomial.bind₁ (coefficientVariable η) p) ≠ 0
    rw [evaluate_replacement]
    simp only [leading_unchanged_entry]
    exact hp
  obtain ⟨B, hB, d, hd, hz⟩ := power_zero_in_every_principal_open f hinit
  let ζ := withLeading η B
  have hζ : ζ ∈ U := by
    apply hsub
    simpa only [f, ζ, evaluate_replacement] using hB
  have hpower : (coefficients ζ 1 ^ d) 1 1 = 0 := by simpa only [ζ, leading_replaced] using hz
  have hzero := quotient_power_zero ζ hd hpower
  have hrank := hall ζ hζ (2*(d : ℤ)+1) 1 d
  rw [hzero, Matrix.rank_zero] at hrank
  exact (Nat.ne_of_gt (positive_requested_rank d hd)) hrank.symm
