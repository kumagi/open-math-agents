import Excursions
import TailWords

namespace A361190

theorem stays_initial {x y : ℤ} {w : List Letter} (h : stays x y w) :
    allowed x y :=
  (stays_iff_prefix x y w).mp h 0 (by omega)

theorem length_from_down_count {w : List Letter} (h : endpoint 0 0 w = (0,0)) :
    w.length = 4 * w.count .down := by
  have hc := counts_eq_length w
  rw [endpoint_counts, Prod.mk.injEq] at h
  omega

theorem full_iff (b : List Bool) (rest : DownBlocks) :
    (stays 0 0 (.more b rest : DownBlocks).decode ∧
      endpoint 0 0 (.more b rest : DownBlocks).decode = (0,0)) ↔
    ∃ r s : ℕ, b = List.replicate (r+1) true ∧
      legalWalk (r,0) (0,s) rest.middle ∧ rest.lastBits = List.replicate (s+2) false := by
  rw [DownBlocks.decode, first_down, bit_run_endpoint, endpoint]
  constructor
  · rintro ⟨⟨hzero, hst⟩,hret⟩
    have hpos : 0 ≤ (b.count true : ℤ) - 1 := (stays_initial hst).1
    let r := b.count true - 1
    have hr : r+1 = b.count true := by dsimp [r]; omega
    have hcast : (r : ℤ) = (b.count true : ℤ)-1 := by omega
    have hz : stays (r : ℤ) ((0 : ℤ)+2) rest.decode ∧
        endpoint (r : ℤ) ((0 : ℤ)+2) rest.decode = (0,0) := by
      rw [hcast]
      exact ⟨hst, by simpa [hzero] using hret⟩
    obtain ⟨s, hs, hLast⟩ := (suffix_iff (r,0) rest).mp hz
    exact ⟨r,s,by rw [hr]; exact true_only hzero,hs,hLast⟩
  · rintro ⟨r,s,hb,hs,hLast⟩
    obtain ⟨hst,hret⟩ := (suffix_iff (r,0) rest).mpr ⟨s,hs,hLast⟩
    rw [hb]
    simpa [List.count_replicate, Nat.cast_add] using And.intro hst hret

abbrev ExcursionData (n : ℕ) :=
  (r : Fin (n+1)) × (s : Fin (2*n+1)) × PathWords n (r,0) (0,s)

noncomputable def assembledExcursion (n : ℕ) (w : ExcursionData n) : DownBlocks :=
  let r := w.1
  let s := w.2.1
  let path := pathWordEquiv n (r,0) (0,s) w.2.2
  .more (List.replicate (r+1) true) (assemble path.1 (List.replicate (s+2) false))

noncomputable def listedOfData (n : ℕ) (w : ExcursionData n) :
    ListedExcursion (4*(n+1)) := by
  let q := assembledExcursion n w
  have hvalid : stays 0 0 q.decode ∧ endpoint 0 0 q.decode = (0,0) := by
    apply (full_iff _ _).mpr
    refine ⟨w.1, w.2.1, rfl, ?_, by simp⟩
    rw [middle_assemble]
    exact (pathWordEquiv n (w.1,0) (0,w.2.1) w.2.2).2.2
  have hcount : q.decode.count .down = n+1 := by
    rw [down_count]
    simp only [q, assembledExcursion, DownBlocks.middle, middle_assemble, List.length_cons]
    rw [(pathWordEquiv n (w.1,0) (0,w.2.1) w.2.2).2.1]
  have hlen := (length_from_down_count hvalid.2).trans (congrArg (4 * ·) hcount)
  exact ⟨⟨q.decode,hlen⟩,hvalid⟩

noncomputable def excursionDataEquiv (n : ℕ) :
    ExcursionData n ≃ ListedExcursion (4*(n+1)) := by
  apply Equiv.ofBijective (listedOfData n)
  constructor
  · rintro ⟨r,s,path⟩ ⟨r',s',path'⟩ hh
    have he := congrArg (fun x : ListedExcursion (4*(n+1)) => encode x.1.toList) hh
    change encode (assembledExcursion n ⟨r,s,path⟩).decode =
      encode (assembledExcursion n ⟨r',s',path'⟩).decode at he
    rw [encode_decode, encode_decode] at he
    obtain ⟨hr, he⟩ := DownBlocks.more.inj he
    have hr' : r = r' := by
      apply Fin.ext
      have hh := congrArg List.length hr
      simpa using hh
    subst r'
    have hs' : s = s' := by
      apply Fin.ext
      have hh := congrArg (fun w : DownBlocks => w.lastBits.length) he
      simpa using hh
    subst s'
    have hp := congrArg DownBlocks.middle he
    have hp' : path = path' := by
      apply (pathWordEquiv n (r,0) (0,s)).injective
      apply Subtype.ext
      simpa using hp
    subst path'
    rfl
  · rintro ⟨⟨w,hlen⟩,hst,hret⟩
    have hd := (closed_counts hlen hret).2.1
    cases he : encode w with
    | final b =>
      have hf := congrArg DownBlocks.decode he
      rw [decode_encode] at hf
      rw [hf, down_count] at hd
      simp [DownBlocks.middle] at hd
    | more b rest =>
      have hf : (.more b rest : DownBlocks).decode = w := by rw [← he, decode_encode]
      have ht : rest.middle.length = n := by
        rw [← hf, down_count, DownBlocks.middle, List.length_cons] at hd
        omega
      obtain ⟨r,s,hb,hlegal,hLast⟩ := (full_iff b rest).mp (by rw [hf]; exact ⟨hst,hret⟩)
      have support := legalWalk_support hlegal
      have hr : r < n+1 := by simpa [ht] using Nat.lt_succ_of_le support.1
      have hs : s < 2*n+1 := by simpa [ht] using Nat.lt_succ_of_le support.2
      let p := (pathWordEquiv n (r,0) (0,s)).symm ⟨rest.middle,ht,hlegal⟩
      refine ⟨⟨⟨r,hr⟩,⟨s,hs⟩,p⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change (assembledExcursion n ⟨⟨r,hr⟩,⟨s,hs⟩,p⟩).decode = w
      rw [← hf]
      apply congrArg DownBlocks.decode
      change DownBlocks.more _ (assemble ((pathWordEquiv n (r,0) (0,s)) p).1 _) = _
      rw [show (pathWordEquiv n (r,0) (0,s)) p = ⟨rest.middle,ht,hlegal⟩ by simp [p]]
      rw [← hb, ← hLast, assemble_middle_lastBits]

end A361190

#print axioms A361190.excursionDataEquiv
