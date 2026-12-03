# Both clauses of A256587 through one trillion

Put $T_i=\lfloor(i+1)(i+2)/4\rfloor$ and $V=\{T_i:i\ge0\}$. Two separate C++17 verifiers checked the complete interval ending at **$2^{40}+63=1,099,511,627,839$**.

* Every $2\le n\le2^{40}+63$ has $n=r+s+t$ with $r,s,t\in V$, $r\le s\le t$ and $s$ odd.
* For every $0\le n\le2^{40}+63$ and each of $(b,c)=(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,2),(2,3)$ there are $r,s,t\in V$ with $n=r+bs+ct$.

The extra 63 inputs complete the final word. The project board previously reported $2^{28}$ for both clauses in note 887198 by @thejaytang. These are exhaustive finite results. The threshold in the analytic eventual-positivity theorem remains ineffective. [Project board](https://lefttosolve.com/p/oeis-a256587) · [Analytic bound](AlmostUniversality.md)

## Two coverage algorithms

The [first program](verify-median-range.cpp) uses the original index formula. For a dyadic input interval it constructs a bitmap of legal bottom-pair sums through a limit $B$. In the odd-median case it marks $r+s$ with $r\le s$ and $s$ odd. In a weighted form it marks $bs+ct$. For each block of 64 consecutive targets starting at $a$, it tries allowed outer values $v\le a$ in decreasing order. A bitmap slice starting at $a-v$ says exactly which targets in that block are represented by this outer term. Each accepted slice has $v\ge B$ and offsets at most $B$, which ensures $s\le v$ for the odd-median clause. The block is complete when every bit has a witness. No individual fallback was needed in either full run. [Odd-median run](median-range-40.log) · [Nine weighted runs](weighted-range-40.log)

The [second program](check-median-gaps.cpp) generates values as square floors of increasing positive odd roots $u\ge3$. It constructs binary pairs directly from odd coordinates, detecting an odd middle floor by $u^2\bmod32\in\{17,25\}$. It partitions the input line at consecutive outer values, uses the opposite bit order, and works within each gap on blocks of at most 512 inputs. Its weighted outer term is $cT_k$ and its pair is $T_i+bT_j$. This differs from the coefficient-one outer term in the first program. Both certify their small prefixes by direct triple enumeration. [Odd-median run](median-ranks-40.log) · [Nine weighted runs](weighted-gaps-40.log)

For reproduction run python3 replay-ranges.py in this directory. An optional power, e.g. 20, checks through $2^{20}+63$ for a shorter run. The script compiles both programs separately, checks the interval boundaries and all nine coefficient pairs, and compares all four full runs with the published outputs. [Replay script](replay-ranges.py)

## A sharp largest-summand search depth on this interval

List the elements of $V$ at most $n$ in descending order. The rank of the first that can be used as the largest term of an odd-median representation is at most **45** throughout the tested interval. This bound is attained, first at **$n=613,751,464,385$**. The gap verifier starts with the actual largest eligible floor for every input, then tries every smaller floor in turn. Its binary table tests all possible pairs at each inspected offset. The last shift needed to finish each block consequently gives the exact maximum rank in that block. The prefix through 16,383 has maximum rank 10 by separate enumeration.

At the first rank-45 input the largest possible coordinate starts at $u=3,133,691$. The successful coordinate is $u-88$, giving $t=613,716,735,100$. Its possible bottom pairs are $(5,679,880,29,049,405)$ and $(1,761,592,32,967,693)$, written as $(r,s)$. A separate Python integer-square-root enumeration checks every candidate at each of the 45 ranks. [Witness verifier](check-depth-witness.py) · [Output](depth-witness-check.log)

The theorem that depth 45 is required at this **specific input** also has a [Lean kernel proof](DepthRecord.lean). It certifies the upper bound on the largest usable index against every smaller pair and checks a depth-45 witness. [Axiom report](depth-record-axioms.log) The full trillion-input range and the global first occurrence use the two compiled verifiers. Arbitrarily long runs requiring unbounded depth follow from the [sieve construction](EndpointBlocks.md).
