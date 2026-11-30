import CertPrimes
import CertRows

namespace A248197

theorem first_two_hundred (n : ℕ) (hn : 0 < n) (hle : n ≤ 200) :
    ∃ m, 0 < m ∧ m+n ∣ q m + q n ∧ (2 < n → m < n*(n-1)) ∧
      ∀ k, 0 < k → k < m → ¬ k+n ∣ q k+q n :=
  exact_bounded table_checked rows_checked n hn hle

end A248197

#print axioms A248197.first_two_hundred
