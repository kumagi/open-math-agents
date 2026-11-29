import Mathlib

/-!
An explicit n-coloring for a linear hypergraph whose larger edges are
intervals in a common vertex order. This includes pairwise disjoint larger edges.
-/

open Finset

namespace EFLDisjointLarge

private theorem interval_labels {n : ℕ} (hn : 0 < n) (blocks : Finset (Finset (Fin n)))
    (hd : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) :
    ∃ label : Fin n → ZMod n, Function.Injective label ∧
      ∀ B ∈ blocks, ∃ c : ZMod n, ∀ x ∈ B, ∃ y ∈ B, label x + label y = c := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let front := blocks.toList.flatMap Finset.toList
  let tail := (univ.filter (fun v : Fin n => v ∉ front)).toList
  let seq := front ++ tail
  have ndFront : front.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun B _ => B.nodup_toList, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hD : Disjoint (blocks.toList[i]) (blocks.toList[j]) := by
      apply hd _ (mem_toList.mp (List.getElem_mem _)) _ (mem_toList.mp (List.getElem_mem _))
      intro he
      exact (Nat.ne_of_lt hij) ((blocks.nodup_toList.getElem_inj_iff).mp he)
    apply List.disjoint_left.mpr
    intro v hv hv'
    exact Finset.disjoint_left.mp hD (mem_toList.mp hv) (mem_toList.mp hv')
  have all : ∀ v : Fin n, v ∈ seq := by
    intro v
    by_cases h : v ∈ front <;> simp [seq, tail, h]
  have nd : seq.Nodup := by
    refine List.nodup_append'.mpr ⟨ndFront, nodup_toList _, ?_⟩
    apply List.disjoint_left.mpr
    intro v hv ht
    exact (mem_filter.mp (mem_toList.mp ht)).2 hv
  have hfin : seq.toFinset = univ := by
    ext v
    simp [all]
  have hnSeq : seq.length = n := by
    rw [← List.toFinset_card_of_nodup nd, hfin, card_univ, Fintype.card_fin]
  let e : Fin seq.length ≃ Fin n := List.Nodup.getEquivOfForallMemList seq nd all
  let label (v : Fin n) : ZMod n := ((e.symm v).val : ZMod n)
  have hsmall (v : Fin n) : (e.symm v).val < n := by
    have h := (e.symm v).isLt
    omega
  have hinj : Function.Injective label := by
    intro a b h
    apply e.symm.injective
    apply Fin.ext
    simpa only [label, ZMod.val_natCast_of_lt (hsmall a), ZMod.val_natCast_of_lt (hsmall b)]
      using congrArg ZMod.val h
  refine ⟨label, hinj, ?_⟩
  intro B hB
  obtain ⟨pre, post, hblocks⟩ := List.append_of_mem (mem_toList.mpr hB)
  let left := pre.flatMap Finset.toList
  let right := post.flatMap Finset.toList ++ tail
  have hseq : seq = left ++ (B.toList ++ right) := by
    simp only [seq, front, hblocks, List.flatMap_append, List.flatMap_cons, List.append_assoc,
      left, right]
  have index_lt (i : ℕ) (hi : i < B.toList.length) : left.length + i < seq.length := by
    rw [hseq, List.length_append, List.length_append]
    omega
  have coord (i : ℕ) (hi : i < B.toList.length) :
      label (B.toList[i]) = ((left.length + i : ℕ) : ZMod n) := by
    let idx : Fin seq.length := ⟨left.length + i, index_lt i hi⟩
    have hget : e idx = B.toList[i] := by
      change seq[left.length + i]'(index_lt i hi) = _
      have he := congrArg (fun (l : List (Fin n)) => l[left.length + i]?) hseq
      rw [List.getElem?_append_right (l₁ := left) (l₂ := B.toList ++ right) (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left (l₁ := B.toList) (l₂ := right) hi,
        List.getElem?_eq_getElem (index_lt i hi), List.getElem?_eq_getElem hi, Option.some.injEq] at he
      exact he
    rw [← hget]
    change ((e.symm (e idx)).val : ZMod n) = _
    rw [e.symm_apply_apply]
  refine ⟨((left.length + left.length + (B.toList.length - 1) : ℕ) : ZMod n), ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hx)
  let j := B.toList.length - 1 - i
  have hj : j < B.toList.length := by dsimp [j]; omega
  refine ⟨B.toList[j], mem_toList.mp (List.getElem_mem hj), ?_⟩
  rw [coord i hi, coord j hj, ← Nat.cast_add]
  congr 1
  dsimp [j]
  omega

private theorem pair_of_mem {α : Type*} [DecidableEq α] {A : Finset α} {x : α}
    (hx : x ∈ A) (hcard : A.card = 2) : ∃ y, y ≠ x ∧ A = {x, y} := by
  have hc : (A.erase x).card = 1 := by rw [card_erase_of_mem hx, hcard]
  obtain ⟨y, hy⟩ := card_eq_one.mp hc
  have hy' : y ∈ A.erase x := by rw [hy]; exact mem_singleton_self _
  exact ⟨y, (mem_erase.mp hy').1, by rw [← hy, insert_erase hx]⟩

private theorem color_from_centers {n : ℕ} (hn : 0 < n) (K : Finset (Finset (Fin n)))
    (hs : ∀ A ∈ K, 2 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (label : Fin n → ZMod n) (hinj : Function.Injective label)
    (center : Finset (Fin n) → ZMod n)
    (hcenter : ∀ L ∈ K, 2 < L.card → ∀ x ∈ L, ∃ y ∈ L, label x + label y = center L)
    (hdistinct : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → 2 < A.card → 2 < B.card →
      (A ∩ B).Nonempty → center A ≠ center B) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let colorZ (B : Finset (Fin n)) : ZMod n :=
    if 2 < B.card then center B else ∑ x ∈ B, label x
  have pairColor {P : Finset (Fin n)} (hP : P.card = 2) {x y : Fin n} (hyx : y ≠ x)
      (hpair : P = {x, y}) : colorZ P = label x + label y := by
    change (if 2 < P.card then center P else ∑ v ∈ P, label v) = _
    rw [if_neg (by omega), hpair, sum_insert (by simp [Ne.symm hyx]), sum_singleton]
  have mixed {L P : Finset (Fin n)} (hL : L ∈ K) (hP : P ∈ K) (hne : L ≠ P)
      (hls : 2 < L.card) (hps : P.card = 2) (hint : (L ∩ P).Nonempty) : colorZ L ≠ colorZ P := by
    intro hcol
    obtain ⟨x, hx⟩ := hint
    obtain ⟨hxL, hxP⟩ := mem_inter.mp hx
    obtain ⟨y, hyx, hpair⟩ := pair_of_mem hxP hps
    rw [pairColor hps hyx hpair, show colorZ L = center L by simp [colorZ, hls]] at hcol
    obtain ⟨z, hz, hzc⟩ := hcenter L hL hls x hxL
    have hzy : z = y := hinj (add_left_cancel (hzc.trans hcol))
    have hyL : y ∈ L := hzy ▸ hz
    have hyP : y ∈ P := by rw [hpair]; simp
    exact hyx (card_le_one.mp (hlin L hL P hP hne) y (mem_inter.mpr ⟨hyL, hyP⟩) x hx)
  let eq := (ZMod.finEquiv n).toEquiv
  refine ⟨fun B => eq.symm (colorZ B), ?_⟩
  intro A hA B hB hne hint hcol
  have heq := eq.symm.injective hcol
  by_cases hAs : 2 < A.card
  · by_cases hBs : 2 < B.card
    · exact hdistinct A hA B hB hne hAs hBs hint
        (by simpa only [colorZ, if_pos hAs, if_pos hBs] using heq)
    · have hB2 := hs B hB
      exact mixed hA hB hne hAs (by omega) hint heq
  · have hA2 : A.card = 2 := by have := hs A hA; omega
    by_cases hBs : 2 < B.card
    · exact mixed hB hA hne.symm hBs hA2 (by simpa only [inter_comm] using hint) heq.symm
    · have hB2 : B.card = 2 := by have := hs B hB; omega
      obtain ⟨x, hx⟩ := hint
      obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
      obtain ⟨y, hyx, hy⟩ := pair_of_mem hxA hA2
      obtain ⟨z, hzx, hz⟩ := pair_of_mem hxB hB2
      rw [pairColor hA2 hyx hy, pairColor hB2 hzx hz] at heq
      have hyz := hinj (add_left_cancel heq)
      exact hne (by rw [hy, hz, hyz])


/-- Disjoint large edges and arbitrary 2-edges of a linear hypergraph admit `n` colors. -/
theorem color {n : ℕ} (hn : 0 < n) (K : Finset (Finset (Fin n)))
    (hs : ∀ A ∈ K, 2 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hbig : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → 2 < A.card → 2 < B.card → Disjoint A B) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  let big := K.filter (fun B => 2 < B.card)
  have hdis : ∀ A ∈ big, ∀ B ∈ big, A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    obtain ⟨hAK, hAs⟩ := mem_filter.mp hA
    obtain ⟨hBK, hBs⟩ := mem_filter.mp hB
    exact hbig A hAK B hBK hne hAs hBs
  obtain ⟨label, hinj, hc⟩ := interval_labels hn big hdis
  have hasCenter (B : Finset (Fin n)) : ∃ c : ZMod n, B ∈ big →
      ∀ x ∈ B, ∃ y ∈ B, label x + label y = c := by
    by_cases hb : B ∈ big
    · obtain ⟨c, hcB⟩ := hc B hb
      exact ⟨c, fun _ => hcB⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  choose center hcenter using hasCenter
  apply color_from_centers hn K hs hlin label hinj center
  · intro A hA hAs
    exact hcenter A (mem_filter.mpr ⟨hA, hAs⟩)
  · intro A hA B hB hne hAs hBs h
    obtain ⟨x, hx⟩ := h
    exact (Finset.disjoint_left.mp (hbig A hA B hB hne hAs hBs)
      (mem_inter.mp hx).1 (mem_inter.mp hx).2).elim

/-- If the large edges of a linear hypergraph are intervals in one vertex order,
all edges can be colored with `n` colors. Different large edges may meet. -/
theorem color_of_intervals {n : ℕ} (hn : 0 < n) (K : Finset (Finset (Fin n)))
    (hs : ∀ A ∈ K, 2 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (e : Fin n ≃ Fin n)
    (hinterval : ∀ B ∈ K, 2 < B.card → ∃ l r : Fin n, ∀ x : Fin n,
      x ∈ B ↔ l.val ≤ (e x).val ∧ (e x).val ≤ r.val) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have ends (B : Finset (Fin n)) : ∃ l r : Fin n, B ∈ K → 2 < B.card → ∀ x : Fin n,
      x ∈ B ↔ l.val ≤ (e x).val ∧ (e x).val ≤ r.val := by
    by_cases h : B ∈ K ∧ 2 < B.card
    · obtain ⟨l, r, hb⟩ := hinterval B h.1 h.2
      exact ⟨l, r, fun _ _ => hb⟩
    · exact ⟨⟨0, hn⟩, ⟨0, hn⟩, fun hB hBsz => (h ⟨hB, hBsz⟩).elim⟩
  choose lo hi hinterval' using ends
  let l (B : Finset (Fin n)) : ℕ := (lo B).val
  let r (B : Finset (Fin n)) : ℕ := (hi B).val
  let label (x : Fin n) : ZMod n := ((e x).val : ZMod n)
  let center (B : Finset (Fin n)) : ZMod n := (l B + r B : ℕ)
  have hmem {B : Finset (Fin n)} (hB : B ∈ K) (hBsz : 2 < B.card) (x : Fin n) :
      x ∈ B ↔ l B ≤ (e x).val ∧ (e x).val ≤ r B := hinterval' B hB hBsz x
  have hln (B : Finset (Fin n)) : l B < n := (lo B).isLt
  have hrn (B : Finset (Fin n)) : r B < n := (hi B).isLt
  have hstrict {B : Finset (Fin n)} (hB : B ∈ K) (hBsz : 2 < B.card) : l B < r B := by
    by_contra h
    have hb : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have hx' := (hmem hB hBsz x).mp hx
      have hy' := (hmem hB hBsz y).mp hy
      exact e.injective (Fin.ext (by omega))
    omega
  have hinj : Function.Injective label := by
    intro x y h
    apply e.injective
    apply Fin.ext
    simpa only [label, ZMod.val_natCast_of_lt (e x).isLt, ZMod.val_natCast_of_lt (e y).isLt]
      using congrArg ZMod.val h
  have hmirror : ∀ B ∈ K, 2 < B.card → ∀ x ∈ B, ∃ y ∈ B, label x + label y = center B := by
    intro B hB hsB x hx
    obtain ⟨hx₁, hx₂⟩ := (hmem hB hsB x).mp hx
    let m := l B + r B - (e x).val
    have hm₁ : l B ≤ m := by dsimp [m]; omega
    have hm₂ : m ≤ r B := by dsimp [m]; omega
    let y := e.symm ⟨m, hm₂.trans_lt (hrn B)⟩
    have hy : (e y).val = m := by simp [y]
    refine ⟨y, (hmem hB hsB y).mpr (by rw [hy]; exact ⟨hm₁, hm₂⟩), ?_⟩
    simp only [label, center, hy, ← Nat.cast_add]
    congr 1
    dsimp [m]
    omega
  have ordered {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K) (hne : A ≠ B)
      (hAs : 2 < A.card) (hBs : 2 < B.card) (hint : (A ∩ B).Nonempty) (hord : l A ≤ l B) :
      center A ≠ center B := by
    obtain ⟨x, hx⟩ := hint
    have hxA := (hmem hA hAs x).mp (mem_inter.mp hx).1
    have hxB := (hmem hB hBs x).mp (mem_inter.mp hx).2
    have hsr := hstrict hB hBs
    have htouch : r A = l B := by
      by_contra h
      have hnext : l B + 1 < n := by have := hrn B; omega
      let u := e.symm (lo B)
      let v := e.symm ⟨l B + 1, hnext⟩
      have hu : (e u).val = l B := by simp [u, l]
      have hv : (e v).val = l B + 1 := by simp [v]
      have huA : u ∈ A := (hmem hA hAs u).mpr (by rw [hu]; omega)
      have huB : u ∈ B := (hmem hB hBs u).mpr (by rw [hu]; omega)
      have hvA : v ∈ A := (hmem hA hAs v).mpr (by rw [hv]; omega)
      have hvB : v ∈ B := (hmem hB hBs v).mpr (by rw [hv]; omega)
      have he := card_le_one.mp (hlin A hA B hB hne) u (mem_inter.mpr ⟨huA, huB⟩)
        v (mem_inter.mpr ⟨hvA, hvB⟩)
      have hval : (e u).val = (e v).val := congrArg (fun x => (e x).val) he
      rw [hu, hv] at hval
      omega
    intro h
    simp only [center, Nat.cast_add, htouch] at h
    rw [add_comm (l B : ZMod n) (r B : ZMod n)] at h
    have hc : (l A : ZMod n) = (r B : ZMod n) := add_right_cancel h
    have hc' := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (hln A), ZMod.val_natCast_of_lt (hrn B)] at hc'
    omega
  apply color_from_centers hn K hs hlin label hinj center hmirror
  intro A hA B hB hne hAs hBs hint
  rcases le_total (l A) (l B) with h | h
  · exact ordered hA hB hne hAs hBs hint h
  · exact (ordered hB hA hne.symm hBs hAs (by simpa only [inter_comm] using hint) h).symm

end EFLDisjointLarge
