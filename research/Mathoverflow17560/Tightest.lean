import CloseBounded

namespace TwoBasesClose

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def tightest : List (ℕ × ℕ) := [(102083400587,281048357297430958), (25250506710,30704924029131668), (236596155544,1065063891618300115), (198650894685,807327623359553789), (132882482430,426853880957643255), (159576510133,570539481527619317), (50501013420,92114772087395004), (17215110148,16731435478016423), (274178953315,1345411553895573695), (102799224909,284178328175499000), (205993285529,855131384496940856), (158587773721,564946700270880395)]

theorem tightest_checked : tightest.all (fun p => checkRow p.1 p.2) = true := by
  decide +kernel

theorem tightest_nonpowers : tightest.all (fun p => decide (p.1 ≠ 2^p.1.log2)) = true := by
  decide +kernel

theorem tightest_excluded {x : ℝ} {m k : ℕ} (hm : (2:ℝ)^x = m)
    (h : (m,k) ∈ tightest) : ¬ ∃ n : ℕ, (3:ℝ)^x = n := by
  rintro ⟨n, hn⟩
  obtain ⟨j, rfl⟩ := row_sound hm hn (List.all_eq_true.mp tightest_checked _ h)
  rw [Real.rpow_natCast] at hm
  have he : m = (2 : ℕ)^j := by exact_mod_cast hm.symm
  have hlog : m.log2 = j := by rw [he, Nat.log2_two_pow]
  have hnop : m ≠ 2^m.log2 :=
    of_decide_eq_true (List.all_eq_true.mp tightest_nonpowers _ h)
  exact hnop (by simpa only [hlog] using he)

end TwoBasesClose

#print axioms TwoBasesClose.tightest_excluded
