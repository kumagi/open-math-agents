import Sparse

/-! Reuse a local lower bound on each disjoint interval of a longer word. -/

namespace GreenSparse

open Finset

theorem shifted_no_red {w : ℕ → Bool} {N a k : ℕ} (h : NoRedTriple w N) (hk : a+k ≤ N) :
    NoRedTriple (fun i => w (a+i)) k := by
  intro x y z hxy hyz hz he hx hy
  exact h (a+x) (a+y) (a+z) (by omega) (by omega) (by omega) (by omega) hx hy

theorem shifted_hits {w : ℕ → Bool} {N a k : ℕ} (h : AllProgressionsHit w N) (hk : a+k ≤ N) :
    AllProgressionsHit (fun i => w (a+i)) k := by
  intro b d hd hbd
  obtain ⟨t, ht, hwt⟩ := h (a+b) d hd (by omega)
  exact ⟨t, ht, by simpa [Nat.add_assoc] using hwt⟩

def translate (a : ℕ) : ℕ ↪ ℕ := ⟨(a+·), fun _ _ => Nat.add_left_cancel⟩

def segment (w : ℕ → Bool) (a k : ℕ) : Finset ℕ :=
  (redSites (fun i => w (a+i)) k).map (translate a)

theorem on_segment {w : ℕ → Bool} {a k x : ℕ} (h : x ∈ segment w a k) :
    a ≤ x ∧ x < a+k ∧ w x = true := by
  obtain ⟨j, hj, rfl⟩ := mem_map.mp h
  obtain ⟨hj, hjw⟩ := mem_filter.mp hj
  have hjk := mem_range.mp hj
  change a ≤ a+j ∧ a+j < a+k ∧ w (a+j) = true
  exact ⟨by omega, by omega, hjw⟩

theorem segment_subset {w : ℕ → Bool} {N a k : ℕ} (hk : a+k ≤ N) :
    segment w a k ⊆ redSites w N := by
  intro x hx
  obtain ⟨_, htop, hred⟩ := on_segment hx
  exact mem_filter.mpr ⟨mem_range.mpr (htop.trans_le hk), hred⟩

theorem segment_disjoint {w : ℕ → Bool} {a b k m : ℕ} (h : a+k ≤ b) :
    Disjoint (segment w a k) (segment w b m) := by
  apply disjoint_left.mpr
  intro x ha hb
  exact (not_lt_of_ge (h.trans (on_segment hb).1)) (on_segment ha).2.1

/-- Cover disjoint contiguous blocks by the same local lower bound. -/
theorem mul_count {N k blocks bound : ℕ} {w : ℕ → Bool}
    (hr : NoRedTriple w N) (hh : AllProgressionsHit w N) (hfit : blocks*k ≤ N)
    (hlocal : ∀ v : ℕ → Bool, NoRedTriple v k → AllProgressionsHit v k →
      bound ≤ (redSites v k).card) :
    blocks*bound ≤ (redSites w N).card := by
  let pieces (i : ℕ) := segment w (i*k) k
  have hsubset : (range blocks).biUnion pieces ⊆ redSites w N := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact segment_subset ((show i*k+k ≤ blocks*k by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (mem_range.mp hi))).trans hfit) hxi
  have hdisj : (↑(range blocks) : Set ℕ).PairwiseDisjoint pieces := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact segment_disjoint (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h))
    · exact (segment_disjoint (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h))).symm
  have hcards : blocks*bound ≤ ∑ i ∈ range blocks, (pieces i).card := by
    simpa using (sum_le_sum fun i hi => by
      have room : i*k+k ≤ N := by
        rw [← Nat.succ_mul]
        exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (mem_range.mp hi))).trans hfit
      simpa [pieces, segment] using hlocal _ (shifted_no_red hr room) (shifted_hits hh room) :
      ∑ _i ∈ range blocks, bound ≤ ∑ i ∈ range blocks, (pieces i).card)
  rw [← card_biUnion hdisj] at hcards
  exact hcards.trans (card_le_card hsubset)

/-- Combine bounds on two consecutive intervals, which may have different lengths. -/
theorem add_count {N k m left right : ℕ} {w : ℕ → Bool}
    (hr : NoRedTriple w N) (hh : AllProgressionsHit w N) (hfit : k+m ≤ N)
    (hleft : ∀ v : ℕ → Bool, NoRedTriple v k → AllProgressionsHit v k →
      left ≤ (redSites v k).card)
    (hright : ∀ v : ℕ → Bool, NoRedTriple v m → AllProgressionsHit v m →
      right ≤ (redSites v m).card) :
    left+right ≤ (redSites w N).card := by
  have hzero : 0+k ≤ N := by omega
  have hsub1 : segment w 0 k ⊆ redSites w N := segment_subset hzero
  have hsub2 : segment w k m ⊆ redSites w N := segment_subset hfit
  have hdis : Disjoint (segment w 0 k) (segment w k m) := segment_disjoint (by omega)
  have hc1 : left ≤ (segment w 0 k).card := by
    simpa [segment] using hleft _ (shifted_no_red hr hzero) (shifted_hits hh hzero)
  have hc2 : right ≤ (segment w k m).card := by
    simpa [segment] using hright _ (shifted_no_red hr hfit) (shifted_hits hh hfit)
  calc
    left+right ≤ (segment w 0 k).card+(segment w k m).card := Nat.add_le_add hc1 hc2
    _ = (segment w 0 k ∪ segment w k m).card := (card_union_of_disjoint hdis).symm
    _ ≤ (redSites w N).card := card_le_card (union_subset hsub1 hsub2)

theorem one_in_nineteen {w : ℕ → Bool} (hh : AllProgressionsHit w 19) :
    1 ≤ (redSites w 19).card := by
  obtain ⟨t, hlt, ht⟩ := hh 0 1 (by decide) (by decide)
  have ht' : w t = true := by simpa using ht
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_range.mpr hlt, ht'⟩⟩

end GreenSparse

#print axioms GreenSparse.mul_count
#print axioms GreenSparse.add_count
