import PrimeData

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def chunks : List (List ℕ × ℕ) := [(chunk00, 384), (chunk01, 384), (chunk02, 384), (chunk03, 384), (chunk04, 384), (chunk05, 384), (chunk06, 384), (chunk07, 384), (chunk08, 384), (chunk09, 384), (chunk10, 384), (chunk11, 384), (chunk12, 384), (chunk13, 384), (chunk14, 384), (chunk15, 384), (chunk16, 384), (chunk17, 384), (chunk18, 384), (chunk19, 384), (chunk20, 384), (chunk21, 384), (chunk22, 384), (chunk23, 384), (chunk24, 384), (chunk25, 384), (chunk26, 384), (chunk27, 384), (chunk28, 384), (chunk29, 384), (chunk30, 223)]

def chunkLookup : List (List ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (xs,w)::rest, j => if j < w then xs.getD j 0 else chunkLookup rest (j-w)

private theorem chunkLookup_eq (chunks : List (List ℕ × ℕ)) (j : ℕ)
    (hc : ∀ c ∈ chunks, c.1.length = c.2) :
    chunkLookup chunks j = (chunks.map Prod.fst).flatten.getD j 0 := by
  induction chunks generalizing j with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨xs,w⟩ := c
    have hl : xs.length = w := hc (xs,w) (by simp)
    have hr : ∀ c ∈ rest, c.1.length = c.2 :=
      fun c h => hc c (List.mem_cons_of_mem _ h)
    simp only [chunkLookup, List.map_cons, Prod.fst, List.flatten_cons, List.getD,
      List.getElem?_append, hl]
    by_cases hj : j < w
    · simp [hj]
    · simp [hj, ih _ hr, List.getD]

private theorem chunks_ok : chunks.all (fun c => decide (c.1.length = c.2)) = true := by
  decide +kernel

private theorem chunks_primes : (chunks.map Prod.fst).flatten = primes := by
  rfl

def lookup (n : ℕ) := chunkLookup chunks (n-1)

private theorem lookup_eq (n : ℕ) : lookup n = primes.getD (n-1) 0 := by
  unfold lookup
  rw [chunkLookup_eq chunks (n-1) (fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp chunks_ok _ hc)), chunks_primes]

theorem lookup_eq_p (table_checked : sequenceOK 0 primes = true) {n : ℕ} (hn : 0 < n) (hv : n ≤ primes.length) :
    lookup n = p n := by
  have hlt : n-1 < primes.length := by omega
  rw [lookup_eq, List.getD_eq_getElem _ _ hlt, p]
  simpa using (sequence_nth (Nat.count_zero Nat.Prime) table_checked (n-1) hlt).symm

def primeCount : ℕ := 11743
private theorem primeCount_eq : primes.length = primeCount := by decide +kernel

def validDouble (n : ℕ) : Bool :=
  decide (0 < n ∧ n ≤ primeCount ∧ 0 < lookup n ∧ lookup n ≤ primeCount)

theorem lookup_double (table_checked : sequenceOK 0 primes = true) {n : ℕ} (h : validDouble n = true) : lookup (lookup n) = q n := by
  obtain ⟨hn,hb,hq,hqb⟩ := of_decide_eq_true h
  rw [← primeCount_eq] at hb hqb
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
