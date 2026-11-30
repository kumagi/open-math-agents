import TwinSums

/-! A checked table of twin indices lets many witnesses share one primality check. -/

namespace TwinSums

def isTwinSmall (i : ℕ) : Bool :=
  decide (0 < i) && isPrimeSmall (6*i-1) && isPrimeSmall (6*i+1)

theorem isTwinSmall_sound {i : ℕ} (h : isTwinSmall i = true) : TwinIndex i := by
  simp only [isTwinSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, isPrimeSmall_sound h.1.2, isPrimeSmall_sound h.2⟩

def checkTableBlock (mask start count : ℕ) : Bool :=
  (List.range' start count).all (fun i => !mask.testBit i || isTwinSmall i)

def TableRange (mask start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → mask.testBit i = true → TwinIndex i

theorem table_block {mask start count stop : ℕ}
    (hsize : start+count = stop) (hcheck : checkTableBlock mask start count = true) :
    TableRange mask start stop := by
  intro i hlo hhi hi
  have hmem : i ∈ List.range' start count :=
    List.mem_range'.mpr ⟨i-start, by omega, by omega⟩
  have h := List.all_eq_true.mp hcheck i hmem
  exact isTwinSmall_sound (by simpa [hi] using h)

theorem join_table {mask lo mid hi : ℕ}
    (left : TableRange mask lo mid) (right : TableRange mask mid hi) :
    TableRange mask lo hi := by
  intro i hlo hhi ht
  by_cases hm : i < mid
  · exact left i hlo hm ht
  · exact right i (by omega) hhi ht

def checkWitness (mask n i : ℕ) : Bool :=
  decide (i < n) && mask.testBit i && mask.testBit (n-i)

def checkWitnesses (mask start : ℕ) (entries : List ℕ) : Bool :=
  (entries.zipIdx start).all (fun pair => checkWitness mask pair.2 pair.1)

def Covered (start stop : ℕ) : Prop :=
  ∀ n, start ≤ n → n < stop → Represents n

theorem witness_block {mask tableEnd start stop : ℕ} {entries : List ℕ}
    (table : TableRange mask 0 tableEnd) (hstop : stop ≤ tableEnd)
    (hsize : start+entries.length = stop) (check : checkWitnesses mask start entries = true) :
    Covered start stop := by
  intro n hlo hhi
  let k := n-start
  have hk : k < entries.length := by dsimp [k]; omega
  have hz : k < (entries.zipIdx start).length := by simpa using hk
  have hc := List.all_eq_true.mp check _ (List.getElem_mem (n := k) (h := hz))
  rw [List.getElem_zipIdx] at hc
  have he : start+k = n := by dsimp [k]; omega
  simp only [Nat.add_comm k start, he] at hc
  obtain ⟨⟨hlt, hleft⟩, hright⟩ := (by simpa only [checkWitness, Bool.and_eq_true,
    decide_eq_true_eq] using hc : (entries[k] < n ∧ mask.testBit entries[k] = true) ∧
    mask.testBit (n-entries[k]) = true)
  exact ⟨entries[k], n-entries[k], table _ (by omega) (by omega) hleft,
    table _ (by omega) (by omega) hright, by omega⟩

theorem join_covered {lo mid hi : ℕ} (left : Covered lo mid) (right : Covered mid hi) :
    Covered lo hi := by
  intro n hlo hhi
  by_cases hm : n < mid
  · exact left n hlo hm
  · exact right n (by omega) hhi

end TwinSums
