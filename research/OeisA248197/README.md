# Least witnesses for A248197 through n = 6,000,000

Write $P_k$ for the $k$-th prime with $P_1=2$, and $Q_k=P_{P_k}$.
A witness at $n$ is a positive $m$ for which $m+n$ divides $Q_m+Q_n$.

The six compressed tables cover every $1\le n\le6{,}000{,}000$ with
its exact least witness, and every $n>2$ satisfies $m<n(n-1)$.
In the sixth million the largest witness is $m=7{,}822{,}588{,}340$
at $n=5{,}148{,}061$. The respective double primes are
$Q_m=5{,}524{,}584{,}591{,}947$ and $Q_n=1{,}797{,}307{,}159$,
with quotient 706. The record for the entire table remains
$m=18{,}630{,}745{,}944$ at $n=3{,}977{,}668$.

The sixth-million pass leaves 58,693 indices after testing the first
20 million values of $m$. The anchored search resolves all of them,
and its final block ends at $m=7{,}822{,}589{,}184$. The independent
quotient-summation implementation verifies primality and both ranks
at each of the 58,693 witness endpoints and at both boundaries of
the anchored search.

## Replay the sixth million terms

    ./scan search double-primes.bin 6000000 4 --from 5000001 > initial-sixth.tsv
    awk '$1=="unresolved"{print $2}' initial-sixth.tsv > pending-sixth.txt
    ./anchored-tail double-primes.bin pending-sixth.txt 20000001 12000000000 > tail-sixth.tsv
    diff -u tail-sixth-million.tsv tail-sixth.tsv
    awk '$1=="witness"' tail-sixth.tsv > sixth-resolved.tsv
    ./audit-ranks double-primes.bin sixth-resolved.tsv | sort -n > ranks-sixth.tsv
    diff -u tail-ranks-sixth-million.tsv ranks-sixth.tsv
    python3 audit-extension.py sixth-resolved.tsv ranks-sixth.tsv
    python3 join-results.py initial-sixth.tsv sixth-resolved.tsv 6000000 --from 5000001 > witnesses-sixth.tsv
    gzip -cd witnesses5000001-6000000.tsv.gz | diff -u - witnesses-sixth.tsv
    ./audit-endpoints < sixth-endpoints.tsv | diff -u sixth-endpoints.tsv -

## Through five million

Every $1\le n\le5{,}000{,}000$ now has an exact least witness, and
every $n>2$ in this range satisfies $m<n(n-1)$. The five archives
cover consecutive million-term intervals. The largest witness
in the fifth million is $m=9{,}997{,}052{,}426$ at $n=4{,}356{,}618$.
Its double primes are $Q_m=7{,}199{,}523{,}154{,}739$ and
$Q_n=1{,}491{,}356{,}941$, with quotient 720.
The earlier fourth-million record remains larger.

The initial fifth-million pass leaves 42,962 candidates after the first
20 million values of $m$. The anchored tail resolves all but one
by $m=9{,}000{,}000{,}000$. A contiguous adaptive pass reaches the
remaining least witness. An independent quotient-summation audit
checks primality and both ranks of both endpoints for all 42,962 tail
witnesses. It separately checks the two boundaries of the last pass.

## Replay the fifth million terms

    ./scan search double-primes.bin 5000000 4 --from 4000001 > initial-fifth.tsv
    awk '$1=="unresolved"{print $2}' initial-fifth.tsv > pending-fifth.txt
    ./anchored-tail double-primes.bin pending-fifth.txt 20000001 9000000000 > tail-fifth.tsv
    diff -u tail-fifth-million.tsv tail-fifth.tsv
    ./single-tail double-primes.bin 4356618 9000000001 13000000000 0 > replay-last.tsv
    diff -u fifth-single-9-13b.tsv replay-last.tsv
    python3 verify-single-tail.py double-primes.bin 4356618 tail-fifth.tsv replay-last.tsv
    awk '$1=="witness"' tail-fifth.tsv replay-last.tsv > fifth-resolved.tsv
    ./audit-ranks double-primes.bin fifth-resolved.tsv | sort -n > ranks-fifth.tsv
    diff -u tail-ranks-fifth-million.tsv ranks-fifth.tsv
    python3 audit-extension.py fifth-resolved.tsv ranks-fifth.tsv
    python3 join-results.py initial-fifth.tsv fifth-resolved.tsv 5000000 --from 4000001 > witnesses-fifth.tsv
    gzip -cd witnesses4000001-5000000.tsv.gz | diff -u - witnesses-fifth.tsv
    ./audit-endpoints < fifth-endpoints.tsv | diff -u fifth-endpoints.tsv -

## Through four million


Every $1\le n\le4{,}000{,}000$ now has an exact least witness.
Every $n>2$ in the range satisfies $m<n(n-1)$. The largest witness through four million is
$m=18{,}630{,}745{,}944$ at $n=3{,}977{,}668$, with
$Q_m=14{,}086{,}504{,}075{,}223$, $Q_n=1{,}346{,}975{,}449$,
and quotient 756. The fourth-million archive has 1,000,000 consecutive
rows, and all 999,999 entries from the previous archive agree exactly.

Of the 28,465 inputs without a witness in the first 20 million values
of $m$, the anchored sieve finds 28,464 by $m=7{,}000{,}000{,}000$.
Eight contiguous single-index reports extend the coverage to the
last witness. Independent quotient summation checks the inner
and outer prime ranks and primality for both endpoints of all
28,465 witnesses. The same procedure separately checks the nine
boundaries used in the last search.

## Replay the fourth million terms

    ./scan search double-primes.bin 4000000 4 --from 3000001 > initial-fourth.tsv
    awk '$1=="unresolved"{print $2}' initial-fourth.tsv > pending-fourth.txt
    ./anchored-tail double-primes.bin pending-fourth.txt 20000001 7000000000 > tail-fourth.tsv
    diff -u tail-fourth-million.tsv tail-fourth.tsv
    c++ -O3 -std=c++17 -pthread single-tail.cpp -lprimesieve -o single-tail
    for range in '7 8 1000000' '8 9 1000000' '9 10 0' '10 11 0' '11 13 0' '13 15 0' '15 18 0' '18 21 0'; do
      read -r lo hi step <<< "$range"
      ./single-tail double-primes.bin 3977668 "$((lo*1000000000+1))" "$((hi*1000000000))" "$step" > "replay-$lo-$hi"b.tsv
      diff -u "single-$lo-$hi"b.tsv "replay-$lo-$hi"b.tsv
    done
    python3 verify-single-tail.py double-primes.bin 3977668 tail-fourth.tsv replay-7-8b.tsv replay-8-9b.tsv replay-9-10b.tsv replay-10-11b.tsv replay-11-13b.tsv replay-13-15b.tsv replay-15-18b.tsv replay-18-21b.tsv
    awk '$1=="witness"' tail-fourth.tsv replay-7-8b.tsv replay-8-9b.tsv replay-9-10b.tsv replay-10-11b.tsv replay-11-13b.tsv replay-13-15b.tsv replay-15-18b.tsv replay-18-21b.tsv > fourth-resolved.tsv
    ./audit-ranks double-primes.bin fourth-resolved.tsv | sort -n > ranks-fourth.tsv
    diff -u tail-ranks-fourth-million.tsv ranks-fourth.tsv
    python3 audit-extension.py fourth-resolved.tsv ranks-fourth.tsv
    python3 join-results.py initial-fourth.tsv fourth-resolved.tsv 4000000 --from 3000001 > witnesses-fourth.tsv
    gzip -cd witnesses3000001-4000000.tsv.gz | diff -u - witnesses-fourth.tsv
    c++ -O3 -std=c++17 -pthread audit-endpoints.cpp -o audit-endpoints
    ./audit-endpoints < fourth-endpoints.tsv | diff -u fourth-endpoints.tsv -

The single-index sieve advances between exact double-prime ranks.
For $m\in(\ell,r]$ the possible quotient lies between
$(Q_\ell+1+Q_n)/(r+n)$ and $(Q_r+Q_n)/(\ell+1+n)$.
When the closed interval has no integer, the entire block is excluded.
Otherwise the sieve enumerates its positions in order. Adaptive
block size uses the remainder at the left endpoint to choose the
next length. The verifier checks every quotient interval and the
contiguity of the logs. The search stops at the first witness.

Lean checks the strict quotient-bound inequalities in all 11,441
excluded blocks from the eight single-index reports. These blocks
cover 11,142,712,636 positions. For each block, the theorem
<code>A248197Skip.skipped_block_sound</code> proves exclusion from
monotonicity of the double primes and the recorded endpoint values.
The prime-rank calculations supply the endpoint values. Lean
separately verifies the first 200 sequence terms as described below.

Run these commands from a checkout of this research directory.

    python3 prepare-skip-lean.py skip-lean single-{7-8,8-9,9-10,10-11,11-13,13-15,15-18,18-21}b.tsv
    bash check-skip-lean.sh /absolute/path/to/formal-conjectures skip-lean

## Through three million

Every $1\le n\le3{,}000{,}000$ has an exact least witness and every
$n>2$ in that range satisfies $m<n(n-1)$. The three archive ranges
are consecutive. In the third million, 16,494 inputs need the
anchored continuation, and the independent rank audit checks
both double-prime ranks and primality of both endpoints for each.
The largest witness through three million is $m=3{,}886{,}094{,}310$
at $n=2{,}215{,}378$, with $Q_m=2{,}592{,}803{,}765{,}249$,
$Q_n=698{,}796{,}647$, and quotient 667.

## Replay the third million terms

```sh
./scan search double-primes.bin 3000000 4 --from 2000001 > initial-third.tsv
awk '$1=="unresolved" {print $2}' initial-third.tsv > pending-third.txt
./anchored-tail double-primes.bin pending-third.txt 20000001 6000000000 > tail-third.tsv
diff -u tail-third-million.tsv tail-third.tsv
./audit-ranks double-primes.bin tail-third.tsv > rank-third.tsv
diff -u tail-ranks-third-million.tsv rank-third.tsv
python3 audit-extension.py tail-third.tsv rank-third.tsv
gzip -cd witnesses1000000.tsv.gz witnesses1000001-2000000.tsv.gz | awk '{print "witness\t"$0}' > initial-three.tsv
cat initial-third.tsv >> initial-three.tsv
python3 join-results.py initial-three.tsv tail-third.tsv 3000000 > witnesses-three.tsv
gzip -cd witnesses2000001-3000000.tsv.gz | diff -u - <(tail -n +2000001 witnesses-three.tsv)
```

## First two million terms

The least witness is now known for every $1\le n\le2{,}000{,}000$.
Every $n>2$ in the range has $m<n(n-1)$. The two archives
`witnesses1000000.tsv.gz` and `witnesses1000001-2000000.tsv.gz`
cover that range in order. The largest witness through four million is
$m=2{,}744{,}942{,}464$ at $n=1{,}498{,}999$. The exact
double primes are $Q_m=1{,}779{,}243{,}873{,}073$ and
$Q_n=450{,}194{,}951$, with quotient 648. For $n>100$ the
largest relative witness remains $n=2479$.

## Replay the second million terms

The 20-million table leaves 6,838 inputs in the new interval.
The exact anchored scan finds all their least witnesses in
increasing order. The independent prime-counting audit checks
primality and both ranks of both endpoints for all 6,838.
The unbounded problem is open.

```sh
./scan search double-primes.bin 2000000 4 --from 1000001 > initial-second.tsv
awk '$1=="unresolved" {print $2}' initial-second.tsv > pending-second.txt
./anchored-tail double-primes.bin pending-second.txt 20000001 3000000000 > tail-second.tsv
diff -u tail-next-million.tsv tail-second.tsv
./audit-ranks double-primes.bin tail-second.tsv > rank-second.tsv
diff -u tail-ranks-next-million.tsv rank-second.tsv
python3 audit-extension.py tail-second.tsv rank-second.tsv
gzip -cd witnesses1000000.tsv.gz | awk '{print "witness\t"$0}' > initial-both.tsv
cat initial-second.tsv >> initial-both.tsv
python3 join-results.py initial-both.tsv tail-second.tsv 2000000 > witnesses-both.tsv
tail -n +1000001 witnesses-both.tsv | gzip -n -c > second.tsv.gz
gzip -cd witnesses1000001-2000000.tsv.gz | diff -u - <(gzip -cd second.tsv.gz)
```

## First million terms

For every $1\le n\le1{,}000{,}000$, the search now gives the least
positive $m$ such that $m+n$ divides $Q_m+Q_n$. Every $n>2$ in the
range satisfies $m<n(n-1)$. The largest witness through four million is
$m=1{,}965{,}762{,}140$ at $n=981{,}124$, with quotient 630.
The complete table is `witnesses1000000.tsv.gz`. The
first 200,000 rows match the earlier table exactly.

## Replay the million-term search

The initial 20-million table leaves 1,070 inputs. The
original segmented streams and a second implementation using
primesieve each find the same 1,068 witnesses up to one billion.
For the two remaining cases, the second implementation continues
from a separately verified anchor. This anchor is
$P_{10^9}=22{,}801{,}763{,}489$ and
$Q_{10^9}=594{,}421{,}377{,}761$.
The two new least witnesses are as follows.

| $n$ | $m$ | $Q_m$ | Quotient |
| ---: | ---: | ---: | ---: |
| 523,122 | 1,856,241,978 | 1,164,055,035,053 | 627 |
| 981,124 | 1,965,762,140 | 1,238,769,308,323 | 630 |

Each anchor uses exact prime counts twice and two primality
checks. The floating-point estimate only selects the argument
for an exact count. After anchoring, two primesieve iterators
enumerate the complete interval. The independent quotient
summation audit checks both ranks and primality of both endpoints
for all 1,070 tail witnesses. The two independent prefix scans
overlap through the billionth double prime.

The initial table command is given below. For the extension,
compile with primesieve 12.18 available and run the following.

```sh
c++ -O3 -std=c++17 -pthread anchored-tail.cpp -lprimesieve -o anchored-tail
./scan search double-primes.bin 1000000 4 > initial-million.tsv
awk '$1=="unresolved" {print $2}' initial-million.tsv > pending-million.txt
./anchored-tail double-primes.bin pending-million.txt 20000001 1000000000 > prefix-million.tsv
awk '$1=="unresolved" {print $2}' prefix-million.tsv > pending-after-billion.txt
./anchored-tail double-primes.bin pending-after-billion.txt 1000000001 2200000000 > after-billion.tsv
awk '$1=="witness"' prefix-million.tsv after-billion.tsv > tail-million.tsv
./audit-ranks double-primes.bin tail-million.tsv > ranks-million.tsv
diff -u tail-all-ranks-million.tsv ranks-million.tsv
python3 audit-million.py tail-initial-million.tsv prefix-million.tsv after-billion.tsv ranks-million.tsv
python3 join-results.py initial-million.tsv tail-million.tsv 1000000 > combined-million.tsv
gzip -cd witnesses1000000.tsv.gz | diff -u - combined-million.tsv
```

## Earlier 200,000-term search

For every $1\le n\le200{,}000$, an exhaustive search gives the least
positive $m$ such that $m+n$ divides $Q_m+Q_n$. For each $n>2$ in this
range, the least witness is strictly below $n(n-1)$. The results for
the first 10,000 indices agree with Zhi-Wei Sun's published table.
The unbounded existence and upper bound remain open.
[OEIS A248197](https://oeis.org/A248197) ·
[Registered statement](https://lefttosolve.com/p/oeis-a248197)

The largest witness in the verified range is $m=135{,}368{,}634$ at
$n=165{,}930$. The two double primes are $66{,}917{,}315{,}723$
and $36{,}758{,}893$, with quotient 494. For $n>100$ the largest
observed ratio $m/[n(n-1)]$ is Sun's example at $n=2479$.
The columns of *witnesses200000.tsv* are $n,m$ and the exact
quotient.

## Exact search

Two segmented prime sieves generate the increasing stream of
$Q_m$. The first sieve gives the ranks $P_m$. The second visits
each rank in turn and records its prime value. The initial run
tests all $m$ up to 20,000,000 and leaves 12 indices unresolved.
A second run recreates the entire stored prefix, then continues
the two sieves until those 12 witnesses have been found.

On a block $l\le m\le r$, every possible integer quotient lies
between the ceiling of $(Q_l+Q_n)/(r+n)$ and the floor of
$(Q_r+Q_n)/(l+n)$. This lets the search skip blocks with no
integer quotient. Inside a block that might contain a witness,
it checks the divisibility directly in increasing order.
*BlockSkip.lean* proves the block rejection rule in Lean, and
*Restrictions.lean* proves that the diagonal is possible only
at $n=1$ and that an off-diagonal solution modulus is coprime
to either double prime. These theorems use the standard axioms.

The rank audit independently reconstructs the inner prime as
$\pi(Q_m)$, checks primality of the inner and outer values, and
checks $\pi(\pi(Q_m))=m$. It uses prime counting by quotient
summation, independently of the segmented sieve. Both endpoints
of each of the 12 added pairs passed the rank audit.

```sh
c++ -O3 -std=c++17 -pthread scan.cpp -o scan
c++ -O3 -std=c++17 -pthread tail.cpp -o tail
c++ -O3 -std=c++17 -pthread audit-ranks.cpp -o audit-ranks
./scan table 20000000 double-primes.bin
./scan search double-primes.bin 200000 4 > initial.tsv
awk '$1=="unresolved" {print $2}' initial.tsv > pending.txt
./tail double-primes.bin pending.txt 20000001 200000000 > tail-check.tsv
./audit-ranks double-primes.bin tail-check.tsv > ranks.tsv
diff -u tail-rank-audit.tsv ranks.tsv
python3 join-results.py initial.tsv tail-check.tsv 200000 > combined.tsv
diff -u witnesses200000.tsv combined.tsv
```

The registered prime indexing is one-based. The neighboring A247824
uses single primes and has a separate refutation of its quadratic
bound. [Formal Conjectures statement and refutation attribution](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/247824.lean)

## Lean verifies the first 60 least witnesses

`A248197.first_sixty` establishes the stated divisibility, strict
quadratic bound for $n>2$, and minimality for every $1\le n\le60$.
The certificate checks the consecutive primes from 2 through the
largest rank needed by the proposed witnesses. It verifies primality
and every gap by structural trial division, then uses the prime-count
identity to interpret the list as the exact sequence `Nat.nth Nat.Prime`.
A second Boolean checker proves both divisibility and exclusion of
all smaller positive witnesses. Both tables are checked with
`decide +kernel`. The final theorem uses only the standard axioms.

Use the Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and
its Mathlib cache. Set `sources` to this research directory and run
the following from that checkout.

```sh
build=$(mktemp -d)
cp "$sources/"*.lean "$build/"
python3 "$sources/generate-lean.py" "$sources/witnesses200000.tsv" 60 "$build/PrimeData.lean"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for file in PrimeTable Restrictions PrimeData Bounded CertPrimes CertRows Result; do
  lake env lean --root="$build" -o "$build/$file.olean" "$build/$file.lean"
done
```

## Lean verifies the first 200 least witnesses

`lean200/Result.lean` proves existence, minimality, and the strict
quadratic bound for each $1\le n\le200$. It independently checks
all 11,743 consecutive primes needed for the two ranks. Splitting
the prime sequence into 31 verified chunks bounds the size of each
kernel check. The row check uses a chunked lookup whose equivalence
to the full list is proved in `Bounded.lean`. Separate row modules
check exact divisibility and exclude every smaller candidate.
The result `A248197.first_two_hundred` uses only the standard axioms.

Use the same pinned Formal Conjectures checkout as above. Set
`sources` to this research directory and run from that checkout.

```sh
build=$(mktemp -d)
cp "$sources/lean200/"*.lean "$build/"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for file in PrimeTable Restrictions; do
  lake env lean --root="$build" -o "$build/$file.olean" "$build/$file.lean"
done
for source in "$build"/PrimeChunk*.lean; do
  lake env lean --root="$build" -o "${source%.lean}.olean" "$source"
done
for file in PrimeData Bounded CertPrimes; do
  lake env lean --root="$build" -o "$build/$file.olean" "$build/$file.lean"
done
for source in "$build"/RowChunk*.lean; do
  lake env lean --root="$build" -o "${source%.lean}.olean" "$source"
done
for file in CertRows Result; do
  lake env lean --root="$build" -o "$build/$file.olean" "$build/$file.lean"
done
```
