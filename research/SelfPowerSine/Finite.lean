import Digits

/-! The first hundred indices give an exact bounded form of the digit hypothesis. -/

namespace SelfPowerSine

open Real

noncomputable def margin (n : ℕ) : ℤ :=
  let digit := ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ)
  min digit ((n:ℤ)-1-digit)

theorem margin_93 : margin 93 = 46 := by
  unfold margin
  simp only [digit_93]
  decide +kernel

set_option maxHeartbeats 0 in
theorem margin_through_100 {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 100) : margin n ≤ 46 := by
  interval_cases n
  · unfold margin
    simp only [digit_2]
    decide +kernel
  · unfold margin
    simp only [digit_3]
    decide +kernel
  · unfold margin
    simp only [digit_4]
    decide +kernel
  · unfold margin
    simp only [digit_5]
    decide +kernel
  · unfold margin
    simp only [digit_6]
    decide +kernel
  · unfold margin
    simp only [digit_7]
    decide +kernel
  · unfold margin
    simp only [digit_8]
    decide +kernel
  · unfold margin
    simp only [digit_9]
    decide +kernel
  · unfold margin
    simp only [digit_10]
    decide +kernel
  · unfold margin
    simp only [digit_11]
    decide +kernel
  · unfold margin
    simp only [digit_12]
    decide +kernel
  · unfold margin
    simp only [digit_13]
    decide +kernel
  · unfold margin
    simp only [digit_14]
    decide +kernel
  · unfold margin
    simp only [digit_15]
    decide +kernel
  · unfold margin
    simp only [digit_16]
    decide +kernel
  · unfold margin
    simp only [digit_17]
    decide +kernel
  · unfold margin
    simp only [digit_18]
    decide +kernel
  · unfold margin
    simp only [digit_19]
    decide +kernel
  · unfold margin
    simp only [digit_20]
    decide +kernel
  · unfold margin
    simp only [digit_21]
    decide +kernel
  · unfold margin
    simp only [digit_22]
    decide +kernel
  · unfold margin
    simp only [digit_23]
    decide +kernel
  · unfold margin
    simp only [digit_24]
    decide +kernel
  · unfold margin
    simp only [digit_25]
    decide +kernel
  · unfold margin
    simp only [digit_26]
    decide +kernel
  · unfold margin
    simp only [digit_27]
    decide +kernel
  · unfold margin
    simp only [digit_28]
    decide +kernel
  · unfold margin
    simp only [digit_29]
    decide +kernel
  · unfold margin
    simp only [digit_30]
    decide +kernel
  · unfold margin
    simp only [digit_31]
    decide +kernel
  · unfold margin
    simp only [digit_32]
    decide +kernel
  · unfold margin
    simp only [digit_33]
    decide +kernel
  · unfold margin
    simp only [digit_34]
    decide +kernel
  · unfold margin
    simp only [digit_35]
    decide +kernel
  · unfold margin
    simp only [digit_36]
    decide +kernel
  · unfold margin
    simp only [digit_37]
    decide +kernel
  · unfold margin
    simp only [digit_38]
    decide +kernel
  · unfold margin
    simp only [digit_39]
    decide +kernel
  · unfold margin
    simp only [digit_40]
    decide +kernel
  · unfold margin
    simp only [digit_41]
    decide +kernel
  · unfold margin
    simp only [digit_42]
    decide +kernel
  · unfold margin
    simp only [digit_43]
    decide +kernel
  · unfold margin
    simp only [digit_44]
    decide +kernel
  · unfold margin
    simp only [digit_45]
    decide +kernel
  · unfold margin
    simp only [digit_46]
    decide +kernel
  · unfold margin
    simp only [digit_47]
    decide +kernel
  · unfold margin
    simp only [digit_48]
    decide +kernel
  · unfold margin
    simp only [digit_49]
    decide +kernel
  · unfold margin
    simp only [digit_50]
    decide +kernel
  · unfold margin
    simp only [digit_51]
    decide +kernel
  · unfold margin
    simp only [digit_52]
    decide +kernel
  · unfold margin
    simp only [digit_53]
    decide +kernel
  · unfold margin
    simp only [digit_54]
    decide +kernel
  · unfold margin
    simp only [digit_55]
    decide +kernel
  · unfold margin
    simp only [digit_56]
    decide +kernel
  · unfold margin
    simp only [digit_57]
    decide +kernel
  · unfold margin
    simp only [digit_58]
    decide +kernel
  · unfold margin
    simp only [digit_59]
    decide +kernel
  · unfold margin
    simp only [digit_60]
    decide +kernel
  · unfold margin
    simp only [digit_61]
    decide +kernel
  · unfold margin
    simp only [digit_62]
    decide +kernel
  · unfold margin
    simp only [digit_63]
    decide +kernel
  · unfold margin
    simp only [digit_64]
    decide +kernel
  · unfold margin
    simp only [digit_65]
    decide +kernel
  · unfold margin
    simp only [digit_66]
    decide +kernel
  · unfold margin
    simp only [digit_67]
    decide +kernel
  · unfold margin
    simp only [digit_68]
    decide +kernel
  · unfold margin
    simp only [digit_69]
    decide +kernel
  · unfold margin
    simp only [digit_70]
    decide +kernel
  · unfold margin
    simp only [digit_71]
    decide +kernel
  · unfold margin
    simp only [digit_72]
    decide +kernel
  · unfold margin
    simp only [digit_73]
    decide +kernel
  · unfold margin
    simp only [digit_74]
    decide +kernel
  · unfold margin
    simp only [digit_75]
    decide +kernel
  · unfold margin
    simp only [digit_76]
    decide +kernel
  · unfold margin
    simp only [digit_77]
    decide +kernel
  · unfold margin
    simp only [digit_78]
    decide +kernel
  · unfold margin
    simp only [digit_79]
    decide +kernel
  · unfold margin
    simp only [digit_80]
    decide +kernel
  · unfold margin
    simp only [digit_81]
    decide +kernel
  · unfold margin
    simp only [digit_82]
    decide +kernel
  · unfold margin
    simp only [digit_83]
    decide +kernel
  · unfold margin
    simp only [digit_84]
    decide +kernel
  · unfold margin
    simp only [digit_85]
    decide +kernel
  · unfold margin
    simp only [digit_86]
    decide +kernel
  · unfold margin
    simp only [digit_87]
    decide +kernel
  · unfold margin
    simp only [digit_88]
    decide +kernel
  · unfold margin
    simp only [digit_89]
    decide +kernel
  · unfold margin
    simp only [digit_90]
    decide +kernel
  · unfold margin
    simp only [digit_91]
    decide +kernel
  · unfold margin
    simp only [digit_92]
    decide +kernel
  · unfold margin
    simp only [digit_93]
    decide +kernel
  · unfold margin
    simp only [digit_94]
    decide +kernel
  · unfold margin
    simp only [digit_95]
    decide +kernel
  · unfold margin
    simp only [digit_96]
    decide +kernel
  · unfold margin
    simp only [digit_97]
    decide +kernel
  · unfold margin
    simp only [digit_98]
    decide +kernel
  · unfold margin
    simp only [digit_99]
    decide +kernel
  · unfold margin
    simp only [digit_100]
    decide +kernel

theorem bounded_H1 (B : ℕ) (hB : B ≤ 46) :
    ∃ n : ℕ, 2 ≤ n ∧ (B:ℤ) ≤ margin n := by
  refine ⟨93, by decide, ?_⟩
  rw [margin_93]
  exact_mod_cast hB

end SelfPowerSine

#print axioms SelfPowerSine.margin_through_100
#print axioms SelfPowerSine.bounded_H1
