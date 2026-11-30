import PrimeData

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem combine (lo last : ℕ) (xs ys : List ℕ)
    (h : sequenceOK lo xs=true) (he : finalLower lo xs=last)
    (h' : sequenceOK last ys=true) : sequenceOK lo (xs++ys)=true := by
  simp only [sequenceOK_append, h, he, h', Bool.true_and]

theorem table_checked : sequenceOK 0 primes = true := by
  unfold primes
  apply combine _ _ _ _ chunkTest00 chunkEnd00
  apply combine _ _ _ _ chunkTest01 chunkEnd01
  apply combine _ _ _ _ chunkTest02 chunkEnd02
  apply combine _ _ _ _ chunkTest03 chunkEnd03
  apply combine _ _ _ _ chunkTest04 chunkEnd04
  apply combine _ _ _ _ chunkTest05 chunkEnd05
  apply combine _ _ _ _ chunkTest06 chunkEnd06
  apply combine _ _ _ _ chunkTest07 chunkEnd07
  apply combine _ _ _ _ chunkTest08 chunkEnd08
  apply combine _ _ _ _ chunkTest09 chunkEnd09
  apply combine _ _ _ _ chunkTest10 chunkEnd10
  apply combine _ _ _ _ chunkTest11 chunkEnd11
  apply combine _ _ _ _ chunkTest12 chunkEnd12
  apply combine _ _ _ _ chunkTest13 chunkEnd13
  apply combine _ _ _ _ chunkTest14 chunkEnd14
  apply combine _ _ _ _ chunkTest15 chunkEnd15
  apply combine _ _ _ _ chunkTest16 chunkEnd16
  apply combine _ _ _ _ chunkTest17 chunkEnd17
  apply combine _ _ _ _ chunkTest18 chunkEnd18
  apply combine _ _ _ _ chunkTest19 chunkEnd19
  apply combine _ _ _ _ chunkTest20 chunkEnd20
  apply combine _ _ _ _ chunkTest21 chunkEnd21
  apply combine _ _ _ _ chunkTest22 chunkEnd22
  apply combine _ _ _ _ chunkTest23 chunkEnd23
  apply combine _ _ _ _ chunkTest24 chunkEnd24
  apply combine _ _ _ _ chunkTest25 chunkEnd25
  apply combine _ _ _ _ chunkTest26 chunkEnd26
  apply combine _ _ _ _ chunkTest27 chunkEnd27
  apply combine _ _ _ _ chunkTest28 chunkEnd28
  apply combine _ _ _ _ chunkTest29 chunkEnd29
  exact chunkTest30

end A248197

#print axioms A248197.table_checked
