import PrimeData

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lookup (n : ℕ) := primes.getD (n-1) 0

theorem lookup_eq_p (table_checked : sequenceOK 0 primes = true) {n : ℕ} (hn : 0 < n) (hv : n ≤ primes.length) :
    lookup n = p n := by
  have hlt : n-1 < primes.length := by omega
  rw [lookup, List.getD_eq_getElem _ _ hlt, p]
  simpa using (sequence_nth (Nat.count_zero Nat.Prime) table_checked (n-1) hlt).symm

def validDouble (n : ℕ) : Bool :=
  decide (0 < n ∧ n ≤ primes.length ∧ 0 < lookup n ∧ lookup n ≤ primes.length)

theorem lookup_double (table_checked : sequenceOK 0 primes = true) {n : ℕ} (h : validDouble n = true) : lookup (lookup n) = q n := by
  obtain ⟨hn,hb,hq,hqb⟩ := of_decide_eq_true h
  rw [lookup_eq_p table_checked hq hqb, lookup_eq_p table_checked hn hb, q]

def rowOK (n m : ℕ) : Bool :=
  validDouble n && (validDouble m &&
    (decide (0 < m ∧ m+n ∣ lookup (lookup m) + lookup (lookup n) ∧
      (2 < n → m < n*(n-1))) &&
    (List.range' 1 (m-1)).all (fun k =>
      validDouble k && decide (¬ k+n ∣ lookup (lookup k) + lookup (lookup n)))))

theorem row_sound (table_checked : sequenceOK 0 primes = true) {n m : ℕ} (h : rowOK n m = true) :
    0 < m ∧ m+n ∣ q m + q n ∧ (2 < n → m < n*(n-1)) ∧
      ∀ k, 0 < k → k < m → ¬ k+n ∣ q k+q n := by
  obtain ⟨hn, hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hm, hrest⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hp, hl⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hm', hd, hs⟩ := of_decide_eq_true hp
  rw [lookup_double table_checked hm, lookup_double table_checked hn] at hd
  refine ⟨hm',hd,hs,?_⟩
  intro k hk hkm
  have hmem : k ∈ List.range' 1 (m-1) := by
    rw [List.mem_range'_1]
    omega
  obtain ⟨hk', hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hl _ hmem)
  have hp' : ¬ k+n ∣ lookup (lookup k) + lookup (lookup n) := of_decide_eq_true hc
  rw [lookup_double table_checked hk', lookup_double table_checked hn] at hp'
  exact hp'

/-- Each bounded witness is positive, has the claimed divisibility, and is least. -/
theorem exact_bounded (table_checked : sequenceOK 0 primes = true)
    (rows_checked : (List.range limit).all (fun i => rowOK (i+1) (witnesses.getD i 0)) = true)
    (n : ℕ) (hn : 0 < n) (hle : n ≤ limit) :
    ∃ m, 0 < m ∧ m+n ∣ q m + q n ∧ (2 < n → m < n*(n-1)) ∧
      ∀ k, 0 < k → k < m → ¬ k+n ∣ q k+q n := by
  have hidx : n-1 ∈ List.range limit := List.mem_range.mpr (by omega)
  have hr := List.all_eq_true.mp rows_checked _ hidx
  rw [show n-1+1=n by omega] at hr
  exact ⟨_, row_sound table_checked hr⟩

end A248197

#print axioms A248197.exact_bounded
