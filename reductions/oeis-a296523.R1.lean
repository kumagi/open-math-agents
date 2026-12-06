import OMAStatements.S_oeis_a296523

/-!
A296523 reduces to inputs not divisible by four. Doubling injects the
representation sets. At the twelve points where a bounded exception
expires, two explicit representations are certified independently.
-/
namespace OMA.R_oeis_a296523_R1
open OMA.S_oeis_a296523

private theorem finite_rep (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  let I : Set ℕ := ↑(Finset.range (n+1))
  have hf : I.Finite := Finset.finite_toSet _
  apply (hf.prod (hf.prod (hf.prod hf))).subset
  rintro ⟨x,y,z,w⟩ ht
  have he : x^2+y^2+z^2+w^2=n := ht.1
  simp only [Set.mem_prod, I, Finset.mem_coe, Finset.mem_range]
  have hx : x ≤ x^2 := by nlinarith
  have hy : y ≤ y^2 := by nlinarith
  have hz : z ≤ z^2 := by nlinarith
  have hw : w ≤ w^2 := by nlinarith
  omega

private theorem cover_insert {D : Finset ℕ} {b d : ℕ} (h : (∀ k ≤ b, ∃ S : Finset ℕ, S ⊆ D ∧ (∑ j ∈ S, j) = k))
    (hd : d ∉ D) (hdb : d ≤ b+1) : (∀ k ≤ (b+d), ∃ S : Finset ℕ, S ⊆ (insert d D) ∧ (∑ j ∈ S, j) = k) := by
  intro k hk
  by_cases hh : k ≤ b
  · obtain ⟨S,hS,hs⟩ := h k hh
    exact ⟨S,fun i hi => Finset.mem_insert_of_mem (hS hi),hs⟩
  · obtain ⟨S,hS,hs⟩ := h (k-d) (by omega)
    have hnot : d ∉ S := fun hi => hd (hS hi)
    refine ⟨insert d S, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hS hi)
    · rw [Finset.sum_insert hnot, hs]
      omega

private theorem cover_super {D E : Finset ℕ}
    (h : (∀ k ≤ (∑ j ∈ D, j), ∃ S : Finset ℕ, S ⊆ D ∧ (∑ j ∈ S, j) = k)) (hDE : D ⊆ E)
    (hb : ∀ j ∈ E, j ≤ (∑ i ∈ D, i)+1) : (∀ k ≤ (∑ j ∈ E, j), ∃ S : Finset ℕ, S ⊆ E ∧ (∑ j ∈ S, j) = k) := by
  classical
  suffices aux : ∀ K : Finset ℕ, Disjoint K D →
      (∀ j ∈ K, j ≤ (∑ i ∈ D, i)+1) → (∀ k ≤ (∑ j ∈ K ∪ D, j), ∃ S : Finset ℕ, S ⊆ (K ∪ D) ∧ (∑ j ∈ S, j) = k) by
    have hed : (E \ D) ∪ D = E := Finset.sdiff_union_of_subset hDE
    rw [← hed]
    exact aux _ Finset.sdiff_disjoint (fun j hj => hb _ (Finset.mem_sdiff.mp hj).1)
  intro K
  induction K using Finset.induction_on with
  | empty => simpa
  | @insert d K hd ih =>
    intro hdis hlim
    have hdk : d ∉ D := fun hmem => Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _) hmem
    have hd' : d ∉ K ∪ D := by simp [hd,hdk]
    have hdis' : Disjoint K D := Finset.disjoint_left.mpr
      (fun j hj => Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem hj))
    have hk := ih hdis' (fun j hj => hlim _ (Finset.mem_insert_of_mem hj))
    have hb' := Finset.sum_le_sum_of_subset_of_nonneg
      (show D ⊆ K ∪ D from Finset.subset_union_right) (f := id) (fun _ _ _ => Nat.zero_le _)
    change (∑ i ∈ D, i) ≤ (∑ i ∈ K ∪ D, i) at hb'
    rw [Finset.insert_union, Finset.sum_insert hd', Nat.add_comm]
    exact cover_insert hk hd' (by have := hlim d (Finset.mem_insert_self _ _); omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_double {q : ℕ} (hq : Practical q) : Practical (2*q) := by
  classical
  let D := q.divisors
  let T := D.image (2 * ·)
  let B := insert 1 T
  let S := ∑ d ∈ D, d
  have hinj : Function.Injective (fun d : ℕ => 2*d) := by intro u v h; change 2*u=2*v at h; omega
  have hn1 : 1 ∉ T := by
    rintro ht
    obtain ⟨v, hV, hv⟩ := Finset.mem_image.mp ht
    omega
  have hsum : ∑ i ∈ B, i = 2*S+1 := by
    rw [Finset.sum_insert hn1, Finset.sum_image hinj.injOn, Finset.mul_sum]
    omega
  have hcover : (∀ k ≤ (∑ i ∈ B, i), ∃ S : Finset ℕ, S ⊆ B ∧ (∑ j ∈ S, j) = k) := by
    rw [hsum]
    intro k hk
    have hhalf : k/2 ≤ S := by omega
    obtain ⟨A,hA,ha⟩ := hq.2 _ hhalf
    let L := A.image (2 * ·)
    have hLT : L ⊆ T := Finset.image_subset_image hA
    have hLS : ∑ i ∈ L, i = 2 * (k/2) := by
      rw [Finset.sum_image hinj.injOn, ← Finset.mul_sum, ha]
    by_cases he : k % 2 = 0
    · exact ⟨L,fun i hi => Finset.mem_insert_of_mem (hLT hi),by omega⟩
    · refine ⟨insert 1 L,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hLT hi)
      · rw [Finset.sum_insert (fun hn => hn1 (hLT hn)), hLS]
        omega
  have hp : 0 < 2*q := by have := hq.1; omega
  have hB : B ⊆ (2*q).divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hv).1,hp.ne'⟩
  have hqS : q ≤ S :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl,hq.1.ne'⟩)
  refine ⟨hp,cover_super hcover hB ?_⟩
  intro j hj
  have hh := Nat.le_of_dvd hp (Nat.mem_divisors.mp hj).1
  rw [hsum]
  omega

private theorem a_four (n : ℕ) : a n ≤ a (4*n) := by
  unfold a
  apply Set.ncard_le_ncard_of_injOn (fun (t : ℕ × ℕ × ℕ × ℕ) =>
    (2*t.1,2*t.2.1,2*t.2.2.1,2*t.2.2.2)) _ _ (finite_rep _)
  · rintro ⟨x,y,z,w⟩ ht
    rcases ht with ⟨h, hx, hzw, q, hq, hh⟩
    change P (4*n) (2*x) (2*y) (2*z) (2*w)
    exact ⟨by nlinarith only [h], by omega, Nat.mul_le_mul_left 2 hzw, 2*q, practical_double hq,
      by nlinarith only [hh]⟩
  · rintro ⟨x,y,z,w⟩ _ ⟨X,Y,Z,W⟩ _ e
    simp only [Prod.mk.injEq] at e ⊢
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_464 : Practical 464 := by
  refine ⟨by decide, ?_⟩
  have he : (464 : ℕ).divisors = {464,232,116,58,29,16,8,4,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({464,232,116,58,29,16,8,4,2,1} : Finset ℕ), j) = 930 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {232,116,58,29,16,8,4,2,1}) (b := 466) (d := 464) (cover_insert (D := {116,58,29,16,8,4,2,1}) (b := 234) (d := 232) (cover_insert (D := {58,29,16,8,4,2,1}) (b := 118) (d := 116) (cover_insert (D := {29,16,8,4,2,1}) (b := 60) (d := 58) (cover_insert (D := {16,8,4,2,1}) (b := 31) (d := 29) (cover_insert (D := {8,4,2,1}) (b := 15) (d := 16) (cover_insert (D := {4,2,1}) (b := 7) (d := 8) (cover_insert (D := {2,1}) (b := 3) (d := 4) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_864 : Practical 864 := by
  refine ⟨by decide, ?_⟩
  have he : (864 : ℕ).divisors = {864,432,288,216,144,108,96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({864,432,288,216,144,108,96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1} : Finset ℕ), j) = 2520 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {432,288,216,144,108,96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 1656) (d := 864) (cover_insert (D := {288,216,144,108,96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 1224) (d := 432) (cover_insert (D := {216,144,108,96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 936) (d := 288) (cover_insert (D := {144,108,96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 720) (d := 216) (cover_insert (D := {108,96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 576) (d := 144) (cover_insert (D := {96,72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 468) (d := 108) (cover_insert (D := {72,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 372) (d := 96) (cover_insert (D := {54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 300) (d := 72) (cover_insert (D := {48,36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 246) (d := 54) (cover_insert (D := {36,32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 198) (d := 48) (cover_insert (D := {32,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 162) (d := 36) (cover_insert (D := {27,24,18,16,12,9,8,6,4,3,2,1}) (b := 130) (d := 32) (cover_insert (D := {24,18,16,12,9,8,6,4,3,2,1}) (b := 103) (d := 27) (cover_insert (D := {18,16,12,9,8,6,4,3,2,1}) (b := 79) (d := 24) (cover_insert (D := {16,12,9,8,6,4,3,2,1}) (b := 61) (d := 18) (cover_insert (D := {12,9,8,6,4,3,2,1}) (b := 45) (d := 16) (cover_insert (D := {9,8,6,4,3,2,1}) (b := 33) (d := 12) (cover_insert (D := {8,6,4,3,2,1}) (b := 24) (d := 9) (cover_insert (D := {6,4,3,2,1}) (b := 16) (d := 8) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 6) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_228 : Practical 228 := by
  refine ⟨by decide, ?_⟩
  have he : (228 : ℕ).divisors = {228,114,76,57,38,19,12,6,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({228,114,76,57,38,19,12,6,4,3,2,1} : Finset ℕ), j) = 560 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {114,76,57,38,19,12,6,4,3,2,1}) (b := 332) (d := 228) (cover_insert (D := {76,57,38,19,12,6,4,3,2,1}) (b := 218) (d := 114) (cover_insert (D := {57,38,19,12,6,4,3,2,1}) (b := 142) (d := 76) (cover_insert (D := {38,19,12,6,4,3,2,1}) (b := 85) (d := 57) (cover_insert (D := {19,12,6,4,3,2,1}) (b := 47) (d := 38) (cover_insert (D := {12,6,4,3,2,1}) (b := 28) (d := 19) (cover_insert (D := {6,4,3,2,1}) (b := 16) (d := 12) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 6) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_144 : Practical 144 := by
  refine ⟨by decide, ?_⟩
  have he : (144 : ℕ).divisors = {144,72,48,36,24,18,16,12,9,8,6,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({144,72,48,36,24,18,16,12,9,8,6,4,3,2,1} : Finset ℕ), j) = 403 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {72,48,36,24,18,16,12,9,8,6,4,3,2,1}) (b := 259) (d := 144) (cover_insert (D := {48,36,24,18,16,12,9,8,6,4,3,2,1}) (b := 187) (d := 72) (cover_insert (D := {36,24,18,16,12,9,8,6,4,3,2,1}) (b := 139) (d := 48) (cover_insert (D := {24,18,16,12,9,8,6,4,3,2,1}) (b := 103) (d := 36) (cover_insert (D := {18,16,12,9,8,6,4,3,2,1}) (b := 79) (d := 24) (cover_insert (D := {16,12,9,8,6,4,3,2,1}) (b := 61) (d := 18) (cover_insert (D := {12,9,8,6,4,3,2,1}) (b := 45) (d := 16) (cover_insert (D := {9,8,6,4,3,2,1}) (b := 33) (d := 12) (cover_insert (D := {8,6,4,3,2,1}) (b := 24) (d := 9) (cover_insert (D := {6,4,3,2,1}) (b := 16) (d := 8) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 6) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_276 : Practical 276 := by
  refine ⟨by decide, ?_⟩
  have he : (276 : ℕ).divisors = {276,138,92,69,46,23,12,6,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({276,138,92,69,46,23,12,6,4,3,2,1} : Finset ℕ), j) = 672 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {138,92,69,46,23,12,6,4,3,2,1}) (b := 396) (d := 276) (cover_insert (D := {92,69,46,23,12,6,4,3,2,1}) (b := 258) (d := 138) (cover_insert (D := {69,46,23,12,6,4,3,2,1}) (b := 166) (d := 92) (cover_insert (D := {46,23,12,6,4,3,2,1}) (b := 97) (d := 69) (cover_insert (D := {23,12,6,4,3,2,1}) (b := 51) (d := 46) (cover_insert (D := {12,6,4,3,2,1}) (b := 28) (d := 23) (cover_insert (D := {6,4,3,2,1}) (b := 16) (d := 12) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 6) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_432 : Practical 432 := by
  refine ⟨by decide, ?_⟩
  have he : (432 : ℕ).divisors = {432,216,144,108,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({432,216,144,108,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1} : Finset ℕ), j) = 1240 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {216,144,108,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 808) (d := 432) (cover_insert (D := {144,108,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 592) (d := 216) (cover_insert (D := {108,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 448) (d := 144) (cover_insert (D := {72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 340) (d := 108) (cover_insert (D := {54,48,36,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 268) (d := 72) (cover_insert (D := {48,36,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 214) (d := 54) (cover_insert (D := {36,27,24,18,16,12,9,8,6,4,3,2,1}) (b := 166) (d := 48) (cover_insert (D := {27,24,18,16,12,9,8,6,4,3,2,1}) (b := 130) (d := 36) (cover_insert (D := {24,18,16,12,9,8,6,4,3,2,1}) (b := 103) (d := 27) (cover_insert (D := {18,16,12,9,8,6,4,3,2,1}) (b := 79) (d := 24) (cover_insert (D := {16,12,9,8,6,4,3,2,1}) (b := 61) (d := 18) (cover_insert (D := {12,9,8,6,4,3,2,1}) (b := 45) (d := 16) (cover_insert (D := {9,8,6,4,3,2,1}) (b := 33) (d := 12) (cover_insert (D := {8,6,4,3,2,1}) (b := 24) (d := 9) (cover_insert (D := {6,4,3,2,1}) (b := 16) (d := 8) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 6) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_72 : Practical 72 := by
  refine ⟨by decide, ?_⟩
  have he : (72 : ℕ).divisors = {72,36,24,18,12,9,8,6,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({72,36,24,18,12,9,8,6,4,3,2,1} : Finset ℕ), j) = 195 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {36,24,18,12,9,8,6,4,3,2,1}) (b := 123) (d := 72) (cover_insert (D := {24,18,12,9,8,6,4,3,2,1}) (b := 87) (d := 36) (cover_insert (D := {18,12,9,8,6,4,3,2,1}) (b := 63) (d := 24) (cover_insert (D := {12,9,8,6,4,3,2,1}) (b := 45) (d := 18) (cover_insert (D := {9,8,6,4,3,2,1}) (b := 33) (d := 12) (cover_insert (D := {8,6,4,3,2,1}) (b := 24) (d := 9) (cover_insert (D := {6,4,3,2,1}) (b := 16) (d := 8) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 6) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_342 : Practical 342 := by
  refine ⟨by decide, ?_⟩
  have he : (342 : ℕ).divisors = {342,171,114,57,38,19,18,9,6,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({342,171,114,57,38,19,18,9,6,3,2,1} : Finset ℕ), j) = 780 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {171,114,57,38,19,18,9,6,3,2,1}) (b := 438) (d := 342) (cover_insert (D := {114,57,38,19,18,9,6,3,2,1}) (b := 267) (d := 171) (cover_insert (D := {57,38,19,18,9,6,3,2,1}) (b := 153) (d := 114) (cover_insert (D := {38,19,18,9,6,3,2,1}) (b := 96) (d := 57) (cover_insert (D := {19,18,9,6,3,2,1}) (b := 58) (d := 38) (cover_insert (D := {18,9,6,3,2,1}) (b := 39) (d := 19) (cover_insert (D := {9,6,3,2,1}) (b := 21) (d := 18) (cover_insert (D := {6,3,2,1}) (b := 12) (d := 9) (cover_insert (D := {3,2,1}) (b := 6) (d := 6) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_216 : Practical 216 := by
  refine ⟨by decide, ?_⟩
  have he : (216 : ℕ).divisors = {216,108,72,54,36,27,24,18,12,9,8,6,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({216,108,72,54,36,27,24,18,12,9,8,6,4,3,2,1} : Finset ℕ), j) = 600 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {108,72,54,36,27,24,18,12,9,8,6,4,3,2,1}) (b := 384) (d := 216) (cover_insert (D := {72,54,36,27,24,18,12,9,8,6,4,3,2,1}) (b := 276) (d := 108) (cover_insert (D := {54,36,27,24,18,12,9,8,6,4,3,2,1}) (b := 204) (d := 72) (cover_insert (D := {36,27,24,18,12,9,8,6,4,3,2,1}) (b := 150) (d := 54) (cover_insert (D := {27,24,18,12,9,8,6,4,3,2,1}) (b := 114) (d := 36) (cover_insert (D := {24,18,12,9,8,6,4,3,2,1}) (b := 87) (d := 27) (cover_insert (D := {18,12,9,8,6,4,3,2,1}) (b := 63) (d := 24) (cover_insert (D := {12,9,8,6,4,3,2,1}) (b := 45) (d := 18) (cover_insert (D := {9,8,6,4,3,2,1}) (b := 33) (d := 12) (cover_insert (D := {8,6,4,3,2,1}) (b := 24) (d := 9) (cover_insert (D := {6,4,3,2,1}) (b := 16) (d := 8) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 6) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem practical_360 : Practical 360 := by
  refine ⟨by decide, ?_⟩
  have he : (360 : ℕ).divisors = {360,180,120,90,72,60,45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1} := by decide +kernel
  rw [he]
  have hsum : (∑ j ∈ ({360,180,120,90,72,60,45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1} : Finset ℕ), j) = 1170 := by decide +kernel
  rw [hsum]
  exact (cover_insert (D := {180,120,90,72,60,45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 810) (d := 360) (cover_insert (D := {120,90,72,60,45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 630) (d := 180) (cover_insert (D := {90,72,60,45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 510) (d := 120) (cover_insert (D := {72,60,45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 420) (d := 90) (cover_insert (D := {60,45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 348) (d := 72) (cover_insert (D := {45,40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 288) (d := 60) (cover_insert (D := {40,36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 243) (d := 45) (cover_insert (D := {36,30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 203) (d := 40) (cover_insert (D := {30,24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 167) (d := 36) (cover_insert (D := {24,20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 137) (d := 30) (cover_insert (D := {20,18,15,12,10,9,8,6,5,4,3,2,1}) (b := 113) (d := 24) (cover_insert (D := {18,15,12,10,9,8,6,5,4,3,2,1}) (b := 93) (d := 20) (cover_insert (D := {15,12,10,9,8,6,5,4,3,2,1}) (b := 75) (d := 18) (cover_insert (D := {12,10,9,8,6,5,4,3,2,1}) (b := 60) (d := 15) (cover_insert (D := {10,9,8,6,5,4,3,2,1}) (b := 48) (d := 12) (cover_insert (D := {9,8,6,5,4,3,2,1}) (b := 38) (d := 10) (cover_insert (D := {8,6,5,4,3,2,1}) (b := 29) (d := 9) (cover_insert (D := {6,5,4,3,2,1}) (b := 21) (d := 8) (cover_insert (D := {5,4,3,2,1}) (b := 15) (d := 6) (cover_insert (D := {4,3,2,1}) (b := 10) (d := 5) (cover_insert (D := {3,2,1}) (b := 6) (d := 4) (cover_insert (D := {2,1}) (b := 3) (d := 3) (cover_insert (D := {1}) (b := 1) (d := 2) (cover_insert (D := ∅) (b := 0) (d := 1) (fun (k : ℕ) (hk : k ≤ 0) => ⟨(∅ : Finset ℕ), Finset.Subset.rfl, by simpa using (Nat.eq_zero_of_le_zero hk).symm⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))

private theorem two_reps {n : ℕ} {u v : ℕ × ℕ × ℕ × ℕ}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2) (hne : u ≠ v) : 2 ≤ a n := by
  rw [← Set.ncard_pair hne]
  apply Set.ncard_le_ncard _ (finite_rep n)
  intro v hv'
  rcases Set.mem_insert_iff.mp hv' with rfl | hh
  · exact hu
  · have ev := Set.mem_singleton_iff.mp hh
    subst v
    exact hv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_thresholds : ∀ n ∈ ({12032,960,1472,1984,2496,4544,1392,1776,1904,2544,3056,4976} : Finset ℕ), 2 ≤ a n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps (u := (32,48,48,80)) (v := (48,96,16,16))
      ⟨by decide, by decide, by decide, 464, practical_464, by decide⟩
      ⟨by decide, by decide, by decide, 864, practical_864, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,4,12)) (v := (8,16,8,24))
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩
      ⟨by decide, by decide, by decide, 144, practical_144, by decide⟩ (by decide)
  · exact two_reps (u := (8,16,24,24)) (v := (28,20,12,12))
      ⟨by decide, by decide, by decide, 144, practical_144, by decide⟩
      ⟨by decide, by decide, by decide, 276, practical_276, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,20,28)) (v := (8,16,8,40))
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩
      ⟨by decide, by decide, by decide, 144, practical_144, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,20,36)) (v := (8,16,24,40))
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩
      ⟨by decide, by decide, by decide, 144, practical_144, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,12,60)) (v := (24,48,8,40))
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩
      ⟨by decide, by decide, by decide, 432, practical_432, by decide⟩ (by decide)
  · exact two_reps (u := (4,8,4,36)) (v := (4,28,4,24))
      ⟨by decide, by decide, by decide, 72, practical_72, by decide⟩
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩ (by decide)
  · exact two_reps (u := (4,8,20,36)) (v := (4,28,20,24))
      ⟨by decide, by decide, by decide, 72, practical_72, by decide⟩
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩ (by decide)
  · exact two_reps (u := (6,42,2,10)) (v := (12,24,20,28))
      ⟨by decide, by decide, by decide, 342, practical_342, by decide⟩
      ⟨by decide, by decide, by decide, 216, practical_216, by decide⟩ (by decide)
  · exact two_reps (u := (4,28,12,40)) (v := (20,40,12,20))
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩
      ⟨by decide, by decide, by decide, 360, practical_360, by decide⟩ (by decide)
  · exact two_reps (u := (6,42,10,34)) (v := (12,24,20,44))
      ⟨by decide, by decide, by decide, 342, practical_342, by decide⟩
      ⟨by decide, by decide, by decide, 216, practical_216, by decide⟩ (by decide)
  · exact two_reps (u := (4,8,36,60)) (v := (4,28,24,60))
      ⟨by decide, by decide, by decide, 72, practical_72, by decide⟩
      ⟨by decide, by decide, by decide, 228, practical_228, by decide⟩ (by decide)

def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → a n = 1 →
  n ∈ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296523.main := by
  intro h1 h2base
  have h2 := finite_thresholds
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := by omega
      have hlo := a_four m
      obtain ⟨hpos,huniq⟩ := ih m (by omega) hm
      refine ⟨by omega, fun he => ?_⟩
      rcases huniq (by omega) with ⟨k,hk⟩|⟨k,hk⟩|⟨k,hk,hm'⟩|⟨k,s,hk,hs,hm'⟩|⟨k,t,hk,ht,hm'⟩
      · left
        refine ⟨k+2, ?_⟩
        rw [hk,pow_add]
        ring
      · right; left
        refine ⟨k+1,?_⟩
        rcases hk with h|h
        · left; rw [h,pow_succ]; ring
        · right; rw [h,pow_succ]; ring
      · by_cases hh : k < 3
        · right; right; left
          refine ⟨k+1,by omega,?_⟩
          rw [hm',pow_succ]; ring
        · have ek : k=3 := by omega
          have em : 4*m = 12032 := by rw [hm',ek]; decide
          have hc := h2 12032 (by decide)
          rw [em] at he
          omega
      · by_cases hh : k < 2
        · right; right; right; left
          refine ⟨k+1,s,by omega,hs,?_⟩
          rw [hm',pow_succ]; ring
        · have ek : k=2 := by omega
          have hh' : 4*m ∈ ({12032,960,1472,1984,2496,4544,1392,1776,1904,2544,3056,4976} : Finset ℕ) := by
            rw [hm',ek]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide
          have hc := h2 _ hh'
          omega
      · by_cases hh : k < 1
        · right; right; right; right
          refine ⟨k+1,t,by omega,ht,?_⟩
          rw [hm',pow_succ]; ring
        · have ek : k=1 := by omega
          have hh' : 4*m ∈ ({12032,960,1472,1984,2496,4544,1392,1776,1904,2544,3056,4976} : Finset ℕ) := by
            rw [hm',ek]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have hc := h2 _ hh'
          omega
    · refine ⟨h1 n hn hd,fun he => ?_⟩
      have hh := h2base n hn hd he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl ⟨0,by decide⟩
      · exact Or.inl ⟨1,by decide⟩
      · exact Or.inr (Or.inl ⟨0,Or.inl (by decide)⟩)
      · exact Or.inr (Or.inl ⟨0,Or.inr (by decide)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨0,by decide,by decide⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,15,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,23,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,31,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,39,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,71,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,87,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,111,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,119,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,159,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,191,by decide,by decide,by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,311,by decide,by decide,by decide⟩)))
end OMA.R_oeis_a296523_R1
