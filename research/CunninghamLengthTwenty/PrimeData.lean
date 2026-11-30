import Pratt

/-! Kernel checks of the generated Lucas certificates. -/

namespace CunninghamCertificates

open CunninghamPratt

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem prime_2 : Nat.Prime 2 := by decide

theorem prime_3 : Nat.Prime 3 := by
  refine certify 3 2 [2] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, (by simp)⟩

theorem prime_5 : Nat.Prime 5 := by
  refine certify 5 2 [2, 2] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, (by simp)⟩⟩

theorem prime_7 : Nat.Prime 7 := by
  refine certify 7 3 [2, 3] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, (by simp)⟩⟩

theorem prime_11 : Nat.Prime 11 := by
  refine certify 11 2 [2, 5] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_5, (by simp)⟩⟩

theorem prime_13 : Nat.Prime 13 := by
  refine certify 13 2 [2, 2, 3] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, (by simp)⟩⟩⟩

theorem prime_19 : Nat.Prime 19 := by
  refine certify 19 2 [2, 3, 3] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, (by simp)⟩⟩⟩

theorem prime_23 : Nat.Prime 23 := by
  refine certify 23 5 [2, 11] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_11, (by simp)⟩⟩

theorem prime_29 : Nat.Prime 29 := by
  refine certify 29 2 [2, 2, 7] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_7, (by simp)⟩⟩⟩

theorem prime_31 : Nat.Prime 31 := by
  refine certify 31 3 [2, 3, 5] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, (by simp)⟩⟩⟩

theorem prime_37 : Nat.Prime 37 := by
  refine certify 37 2 [2, 2, 3, 3] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, (by simp)⟩⟩⟩⟩

theorem prime_47 : Nat.Prime 47 := by
  refine certify 47 5 [2, 23] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_23, (by simp)⟩⟩

theorem prime_59 : Nat.Prime 59 := by
  refine certify 59 2 [2, 29] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_29, (by simp)⟩⟩

theorem prime_131 : Nat.Prime 131 := by
  refine certify 131 2 [2, 5, 13] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_5, eachCons ⟨prime_13, (by simp)⟩⟩⟩

theorem prime_149 : Nat.Prime 149 := by
  refine certify 149 2 [2, 2, 37] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_37, (by simp)⟩⟩⟩

theorem prime_311 : Nat.Prime 311 := by
  refine certify 311 17 [2, 5, 31] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_5, eachCons ⟨prime_31, (by simp)⟩⟩⟩

theorem prime_379 : Nat.Prime 379 := by
  refine certify 379 2 [2, 3, 3, 3, 7] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_7, (by simp)⟩⟩⟩⟩⟩

theorem prime_461 : Nat.Prime 461 := by
  refine certify 461 2 [2, 2, 5, 23] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_5, eachCons ⟨prime_23, (by simp)⟩⟩⟩⟩

theorem prime_5851 : Nat.Prime 5851 := by
  refine certify 5851 2 [2, 3, 3, 5, 5, 13] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_5, eachCons ⟨prime_13, (by simp)⟩⟩⟩⟩⟩⟩

theorem prime_8867 : Nat.Prime 8867 := by
  refine certify 8867 2 [2, 11, 13, 31] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_31, (by simp)⟩⟩⟩⟩

theorem prime_10613 : Nat.Prime 10613 := by
  refine certify 10613 2 [2, 2, 7, 379] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_7, eachCons ⟨prime_379, (by simp)⟩⟩⟩⟩

theorem prime_11657 : Nat.Prime 11657 := by
  refine certify 11657 3 [2, 2, 2, 31, 47] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_31, eachCons ⟨prime_47, (by simp)⟩⟩⟩⟩⟩

theorem prime_18661 : Nat.Prime 18661 := by
  refine certify 18661 10 [2, 2, 3, 5, 311] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_311, (by simp)⟩⟩⟩⟩⟩

theorem prime_20089 : Nat.Prime 20089 := by
  refine certify 20089 7 [2, 2, 2, 3, 3, 3, 3, 31] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_31, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_21227 : Nat.Prime 21227 := by
  refine certify 21227 2 [2, 10613] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_10613, (by simp)⟩⟩

theorem prime_105319 : Nat.Prime 105319 := by
  refine certify 105319 3 [2, 3, 3, 5851] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_5851, (by simp)⟩⟩⟩⟩

theorem prime_200891 : Nat.Prime 200891 := by
  refine certify 200891 2 [2, 5, 20089] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_5, eachCons ⟨prime_20089, (by simp)⟩⟩⟩

theorem prime_323623 : Nat.Prime 323623 := by
  refine certify 323623 3 [2, 3, 3, 3, 13, 461] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_13, eachCons ⟨prime_461, (by simp)⟩⟩⟩⟩⟩⟩

theorem prime_11249897 : Nat.Prime 11249897 := by
  refine certify 11249897 3 [2, 2, 2, 7, 200891] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_7, eachCons ⟨prime_200891, (by simp)⟩⟩⟩⟩⟩

theorem prime_23300857 : Nat.Prime 23300857 := by
  refine certify 23300857 7 [2, 2, 2, 3, 3, 323623] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_3, eachCons ⟨prime_323623, (by simp)⟩⟩⟩⟩⟩⟩

theorem prime_8853216000451 : Nat.Prime 8853216000451 := by
  refine certify 8853216000451 3 [2, 3, 5, 5, 149, 18661, 21227] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_5, eachCons ⟨prime_149, eachCons ⟨prime_18661, eachCons ⟨prime_21227, (by simp)⟩⟩⟩⟩⟩⟩⟩

theorem prime_57213091251741263 : Nat.Prime 57213091251741263 := by
  refine certify 57213091251741263 5 [2, 11657, 105319, 23300857] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_11657, eachCons ⟨prime_105319, eachCons ⟨prime_23300857, (by simp)⟩⟩⟩⟩

theorem prime_3352894966466100254851081 : Nat.Prime 3352894966466100254851081 := by
  refine certify 3352894966466100254851081 7 [2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_6705789932932200509702161 : Nat.Prime 6705789932932200509702161 := by
  refine certify 6705789932932200509702161 7 [2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_13411579865864401019404321 : Nat.Prime 13411579865864401019404321 := by
  refine certify 13411579865864401019404321 31 [2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_26823159731728802038808641 : Nat.Prime 26823159731728802038808641 := by
  refine certify 26823159731728802038808641 23 [2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_53646319463457604077617281 : Nat.Prime 53646319463457604077617281 := by
  refine certify 53646319463457604077617281 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_75949683268775452969189499 : Nat.Prime 75949683268775452969189499 := by
  refine certify 75949683268775452969189499 2 [2, 59, 11249897, 57213091251741263] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_59, eachCons ⟨prime_11249897, eachCons ⟨prime_57213091251741263, (by simp)⟩⟩⟩⟩

theorem prime_107292638926915208155234561 : Nat.Prime 107292638926915208155234561 := by
  refine certify 107292638926915208155234561 31 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_151899366537550905938378999 : Nat.Prime 151899366537550905938378999 := by
  refine certify 151899366537550905938378999 17 [2, 75949683268775452969189499] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_75949683268775452969189499, (by simp)⟩⟩

theorem prime_214585277853830416310469121 : Nat.Prime 214585277853830416310469121 := by
  refine certify 214585277853830416310469121 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_303798733075101811876757999 : Nat.Prime 303798733075101811876757999 := by
  refine certify 303798733075101811876757999 7 [2, 151899366537550905938378999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_151899366537550905938378999, (by simp)⟩⟩

theorem prime_429170555707660832620938241 : Nat.Prime 429170555707660832620938241 := by
  refine certify 429170555707660832620938241 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_607597466150203623753515999 : Nat.Prime 607597466150203623753515999 := by
  refine certify 607597466150203623753515999 7 [2, 303798733075101811876757999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_303798733075101811876757999, (by simp)⟩⟩

theorem prime_858341111415321665241876481 : Nat.Prime 858341111415321665241876481 := by
  refine certify 858341111415321665241876481 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_1215194932300407247507031999 : Nat.Prime 1215194932300407247507031999 := by
  refine certify 1215194932300407247507031999 37 [2, 607597466150203623753515999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_607597466150203623753515999, (by simp)⟩⟩

theorem prime_1716682222830643330483752961 : Nat.Prime 1716682222830643330483752961 := by
  refine certify 1716682222830643330483752961 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_2430389864600814495014063999 : Nat.Prime 2430389864600814495014063999 := by
  refine certify 2430389864600814495014063999 7 [2, 1215194932300407247507031999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_1215194932300407247507031999, (by simp)⟩⟩

theorem prime_3433364445661286660967505921 : Nat.Prime 3433364445661286660967505921 := by
  refine certify 3433364445661286660967505921 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_4860779729201628990028127999 : Nat.Prime 4860779729201628990028127999 := by
  refine certify 4860779729201628990028127999 7 [2, 2430389864600814495014063999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2430389864600814495014063999, (by simp)⟩⟩

theorem prime_6866728891322573321935011841 : Nat.Prime 6866728891322573321935011841 := by
  refine certify 6866728891322573321935011841 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_9721559458403257980056255999 : Nat.Prime 9721559458403257980056255999 := by
  refine certify 9721559458403257980056255999 29 [2, 4860779729201628990028127999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_4860779729201628990028127999, (by simp)⟩⟩

theorem prime_13733457782645146643870023681 : Nat.Prime 13733457782645146643870023681 := by
  refine certify 13733457782645146643870023681 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_19443118916806515960112511999 : Nat.Prime 19443118916806515960112511999 := by
  refine certify 19443118916806515960112511999 7 [2, 9721559458403257980056255999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_9721559458403257980056255999, (by simp)⟩⟩

theorem prime_27466915565290293287740047361 : Nat.Prime 27466915565290293287740047361 := by
  refine certify 27466915565290293287740047361 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_38886237833613031920225023999 : Nat.Prime 38886237833613031920225023999 := by
  refine certify 38886237833613031920225023999 7 [2, 19443118916806515960112511999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_19443118916806515960112511999, (by simp)⟩⟩

theorem prime_54933831130580586575480094721 : Nat.Prime 54933831130580586575480094721 := by
  refine certify 54933831130580586575480094721 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_77772475667226063840450047999 : Nat.Prime 77772475667226063840450047999 := by
  refine certify 77772475667226063840450047999 17 [2, 38886237833613031920225023999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_38886237833613031920225023999, (by simp)⟩⟩

theorem prime_109867662261161173150960189441 : Nat.Prime 109867662261161173150960189441 := by
  refine certify 109867662261161173150960189441 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_155544951334452127680900095999 : Nat.Prime 155544951334452127680900095999 := by
  refine certify 155544951334452127680900095999 7 [2, 77772475667226063840450047999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_77772475667226063840450047999, (by simp)⟩⟩

theorem prime_219735324522322346301920378881 : Nat.Prime 219735324522322346301920378881 := by
  refine certify 219735324522322346301920378881 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_311089902668904255361800191999 : Nat.Prime 311089902668904255361800191999 := by
  refine certify 311089902668904255361800191999 7 [2, 155544951334452127680900095999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_155544951334452127680900095999, (by simp)⟩⟩

theorem prime_439470649044644692603840757761 : Nat.Prime 439470649044644692603840757761 := by
  refine certify 439470649044644692603840757761 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_622179805337808510723600383999 : Nat.Prime 622179805337808510723600383999 := by
  refine certify 622179805337808510723600383999 17 [2, 311089902668904255361800191999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_311089902668904255361800191999, (by simp)⟩⟩

theorem prime_878941298089289385207681515521 : Nat.Prime 878941298089289385207681515521 := by
  refine certify 878941298089289385207681515521 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_1244359610675617021447200767999 : Nat.Prime 1244359610675617021447200767999 := by
  refine certify 1244359610675617021447200767999 7 [2, 622179805337808510723600383999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_622179805337808510723600383999, (by simp)⟩⟩

theorem prime_1757882596178578770415363031041 : Nat.Prime 1757882596178578770415363031041 := by
  refine certify 1757882596178578770415363031041 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 131, 8867, 8853216000451] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_2, eachCons ⟨prime_3, eachCons ⟨prime_5, eachCons ⟨prime_11, eachCons ⟨prime_13, eachCons ⟨prime_19, eachCons ⟨prime_131, eachCons ⟨prime_8867, eachCons ⟨prime_8853216000451, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_2488719221351234042894401535999 : Nat.Prime 2488719221351234042894401535999 := by
  refine certify 2488719221351234042894401535999 7 [2, 1244359610675617021447200767999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_1244359610675617021447200767999, (by simp)⟩⟩

theorem prime_4977438442702468085788803071999 : Nat.Prime 4977438442702468085788803071999 := by
  refine certify 4977438442702468085788803071999 29 [2, 2488719221351234042894401535999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_2488719221351234042894401535999, (by simp)⟩⟩

theorem prime_9954876885404936171577606143999 : Nat.Prime 9954876885404936171577606143999 := by
  refine certify 9954876885404936171577606143999 7 [2, 4977438442702468085788803071999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_4977438442702468085788803071999, (by simp)⟩⟩

theorem prime_19909753770809872343155212287999 : Nat.Prime 19909753770809872343155212287999 := by
  refine certify 19909753770809872343155212287999 7 [2, 9954876885404936171577606143999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_9954876885404936171577606143999, (by simp)⟩⟩

theorem prime_39819507541619744686310424575999 : Nat.Prime 39819507541619744686310424575999 := by
  refine certify 39819507541619744686310424575999 17 [2, 19909753770809872343155212287999] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact eachCons ⟨prime_2, eachCons ⟨prime_19909753770809872343155212287999, (by simp)⟩⟩

end CunninghamCertificates
