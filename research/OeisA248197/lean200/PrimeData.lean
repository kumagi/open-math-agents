import PrimeChunk00
import PrimeChunk01
import PrimeChunk02
import PrimeChunk03
import PrimeChunk04
import PrimeChunk05
import PrimeChunk06
import PrimeChunk07
import PrimeChunk08
import PrimeChunk09
import PrimeChunk10
import PrimeChunk11
import PrimeChunk12
import PrimeChunk13
import PrimeChunk14
import PrimeChunk15
import PrimeChunk16
import PrimeChunk17
import PrimeChunk18
import PrimeChunk19
import PrimeChunk20
import PrimeChunk21
import PrimeChunk22
import PrimeChunk23
import PrimeChunk24
import PrimeChunk25
import PrimeChunk26
import PrimeChunk27
import PrimeChunk28
import PrimeChunk29
import PrimeChunk30
import Restrictions

namespace A248197

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def primes : List ℕ := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30

def witnesses : List ℕ := [
  1, 9, 4, 1, 17, 12, 3, 4, 2, 4, 15, 6, 1, 20,
  4, 74, 4, 3, 2, 8, 9, 5, 3, 17, 5, 9, 8, 26,
  8, 1, 14, 4, 17, 35, 33, 52, 29, 46, 35, 95, 4, 4,
  23, 24, 23, 38, 135, 64, 11, 62, 222, 36, 92, 41, 1, 39,
  6, 37, 3, 18, 21, 50, 43, 26, 69, 5, 13, 14, 29, 4,
  43, 18, 11, 16, 5, 2, 1409, 43, 2, 140, 21, 26, 7, 6,
  105, 14, 67, 22, 5, 54, 25, 53, 148, 112, 18, 18, 37, 50,
  107, 580, 1133, 1031, 11, 21, 52, 35, 7, 66, 1, 16, 78, 1,
  103, 30, 161, 42, 14, 71, 29, 30, 87, 1053, 81, 538, 173, 95,
  5, 91, 81, 392, 33, 50, 3, 15, 41, 74, 3, 27, 38, 80,
  19, 12, 289, 42, 29, 177, 623, 17, 191, 210, 59, 40, 17, 8,
  24, 69, 8, 10, 66, 60, 23, 196, 27, 136, 135, 15, 67, 70,
  13, 98, 6, 44, 7, 361, 274, 139, 146, 35, 83, 8, 178, 43,
  37, 18, 19, 43, 47, 269, 135, 36, 149, 624, 11, 44, 26, 52,
  105, 446, 403, 472]

def limit : ℕ := 200

end A248197
