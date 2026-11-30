import BlockWalk

namespace A361190

def DownBlocks.middle : DownBlocks → List (List Bool)
  | .final _ => []
  | .more b tail => b :: tail.middle

def DownBlocks.lastBits : DownBlocks → List Bool
  | .final b => b
  | .more _ tail => tail.lastBits

def assemble (bits : List (List Bool)) (last : List Bool) : DownBlocks :=
  bits.foldr DownBlocks.more (.final last)

@[simp] theorem middle_assemble (bits : List (List Bool)) (last : List Bool) :
    (assemble bits last).middle = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change b :: (assemble bs last).middle = b :: bs
    rw [ih]

@[simp] theorem lastBits_assemble (bits : List (List Bool)) (last : List Bool) :
    (assemble bits last).lastBits = last := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    exact ih

@[simp] theorem assemble_middle_lastBits (w : DownBlocks) :
    assemble w.middle w.lastBits = w := by
  induction w with
  | final bits => rfl
  | more b rest ih =>
    change DownBlocks.more b (assemble rest.middle rest.lastBits) = _
    rw [ih]

theorem no_down_in_bits (b : List Bool) : Letter.down ∉ b.map bitLetter := by
  simp only [List.mem_map, not_exists, not_and]
  intro v _
  cases v <;> decide

@[simp] theorem down_count (w : DownBlocks) : w.decode.count .down = w.middle.length := by
  induction w with
  | final bits => exact List.count_eq_zero_of_not_mem (no_down_in_bits bits)
  | more b tail ih =>
    rw [DownBlocks.decode, List.count_append, List.count_eq_zero_of_not_mem (no_down_in_bits b)]
    simp [DownBlocks.middle, ih]

theorem false_only {b : List Bool} (h : b.count true = 0) :
    b = List.replicate (b.count false) false := by
  apply List.eq_replicate_iff.mpr
  have hc := count_bool_length b
  refine ⟨by omega, ?_⟩
  intro x hx
  cases x with
  | false => rfl
  | true => exact (List.not_mem_of_count_eq_zero h hx).elim

theorem true_only {b : List Bool} (h : b.count false = 0) :
    b = List.replicate (b.count true) true := by
  apply List.eq_replicate_iff.mpr
  have hc := count_bool_length b
  refine ⟨by omega, ?_⟩
  intro x hx
  cases x with
  | true => rfl
  | false => exact (List.not_mem_of_count_eq_zero h hx).elim

/-- A suffix after a down step stays legal and returns precisely when
its intermediate blocks follow the killed walk and its final letters go left. -/
theorem suffix_iff (x : Site) (w : DownBlocks) :
    (stays (x.1 : ℤ) ((x.2 : ℤ)+2) w.decode ∧
      endpoint (x.1 : ℤ) ((x.2 : ℤ)+2) w.decode = (0,0)) ↔
      ∃ s : ℕ, legalWalk x (0,s) w.middle ∧ w.lastBits = List.replicate (s+2) false := by
  induction w generalizing x with
  | final b =>
    rw [DownBlocks.decode, last_run]
    constructor
    · rintro ⟨hx, hu, hl⟩
      refine ⟨x.2, ?_, ?_⟩
      · exact Prod.ext hx rfl
      · simpa [DownBlocks.lastBits, hl] using false_only hu
    · rintro ⟨s, hpos, hlast⟩
      change x = (0,s) at hpos
      subst x
      change b = List.replicate (s+2) false at hlast
      simp [hlast, List.count_replicate]
  | more b rest ih =>
    rw [DownBlocks.decode, block_stays _ _ (by positivity), bit_run_endpoint, endpoint]
    let X : ℤ := (x.1 : ℤ) + (b.count true : ℤ) - 1
    let Y : ℤ := (x.2 : ℤ) + 2 - (b.count false : ℤ)
    have he : (x.2 : ℤ) + 4 - (b.count false : ℤ) = Y+2 := by dsimp [Y]; ring
    have he' : (x.2 : ℤ)+2-(b.count false : ℤ)+2 = Y+2 := rfl
    rw [he,he']
    change ((0 ≤ X ∧ 0 ≤ Y ∧ stays X (Y+2) rest.decode) ∧ endpoint X (Y+2) rest.decode = (0,0)) ↔
        ∃ s, (∃ z, transition x z b ∧ legalWalk z (0,s) rest.middle) ∧
          rest.lastBits = List.replicate (s+2) false
    constructor
    · rintro ⟨⟨hX,hY,hl⟩,hr⟩
      let z : Site := (X.toNat,Y.toNat)
      have h₁ : (z.1 : ℤ) = X := Int.toNat_of_nonneg hX
      have h₂ : (z.2 : ℤ) = Y := Int.toNat_of_nonneg hY
      have hz : transition x z b := by
        unfold transition
        constructor <;> dsimp [X,Y] at h₁ h₂ <;> omega
      obtain ⟨s, hs, hlast⟩ := (ih z).1 (by rw [h₁,h₂]; exact ⟨hl,hr⟩)
      exact ⟨s, ⟨z,hz,hs⟩, hlast⟩
    · rintro ⟨s, ⟨z,hz,hs⟩, hlast⟩
      obtain ⟨hup,hleft⟩ := hz
      have h₁ : (z.1 : ℤ) = X := by dsimp [X]; omega
      have h₂ : (z.2 : ℤ) = Y := by dsimp [Y]; omega
      rw [← h₁,← h₂]
      obtain ⟨hl,hr⟩ := (ih z).2 ⟨s,hs,hlast⟩
      exact ⟨⟨by positivity,by positivity,hl⟩,hr⟩

end A361190

#print axioms A361190.suffix_iff
