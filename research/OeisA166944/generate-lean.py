"""Translate the independently checkable factor and replay ledger to Lean."""

import argparse
import json
from math import gcd, prod
from pathlib import Path


def names(numbers):
    term = "primes_nil"
    for p in reversed(numbers):
        term = f"(primes_cons prime{p} {term})"
    return term


def intervals(bound, factor_table):
    i, value, big = 2, 4, 2
    while i < bound:
        offset = value-i-1
        es, os = factor_table[offset], factor_table[offset+2]
        hits = [2*p*(i//(2*p)+1) for p in set(es)]
        for p in set(os):
            q = (i-2)//p+1
            hits.append(p*(q if q % 2 else q+1)+2)
        n = min(hits)
        if n > bound:
            yield i, value, big, bound, value+bound-i, big, None, es, os
            return
        prev = value+n-1-i
        d = gcd(n-2 if n % 2 else n, prev)
        assert d > 1
        yield i, value, big, n, prev+d, max(d, big), d, es, os
        i, value, big = n, prev+d, max(d, big)


def write_blocks(out, stem, chunks, start_import, namespace):
    last_module = start_import
    for number, lines in enumerate(chunks):
        module = f"{stem}{number:03}"
        imports = f"import {last_module}\n\n/-! Generated certificate block. -/\n\n"
        header = (
            f"namespace {namespace}\n\n"
            "open A166944Certificates A166944Replay OeisA166944\n\n"
            "set_option maxRecDepth 4096\n"
            "set_option maxHeartbeats 0\n\n"
        )
        (out / f"{module}.lean").write_text(imports+header+"\n\n".join(lines)+f"\n\nend {namespace}\n")
        last_module = module
    return last_module


def chunks(items, size):
    return [items[i:i+size] for i in range(0, len(items), size)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bound", type=int, default=2_000_000_000_000_000_000)
    args = parser.parse_args()
    assert 2 < args.bound <= 2_000_000_000_000_000_000
    certs = json.loads(args.certificate.read_text())
    certs = {kind: {int(p): v for p, v in entries.items()} for kind, entries in certs.items()}
    args.output.mkdir(exist_ok=True, parents=True)
    steps = list(intervals(args.bound, certs["offset_factors"]))
    primes_needed = {2}
    for _, _, m, _, _, _, d, es, os in steps:
        primes_needed.update(es)
        primes_needed.update(os)
        if d is not None and d > max(m, 5):
            primes_needed.update([d, d-2])
    queue = list(primes_needed)
    certificates = certs["prime_certificates"]
    for p in queue:
        for q in certificates[p][1]:
            if q not in primes_needed:
                primes_needed.add(q)
                queue.append(q)
    assert all(prod(certificates[p][1]) == p-1 for p in primes_needed)

    primes = ["theorem prime2 : Nat.Prime 2 := Nat.prime_two"]
    for p in sorted(primes_needed - {2}):
        base, factors = certificates[p]
        primes.append(
            f"theorem prime{p} : Nat.Prime {p} :=\n"
            f"  prime_of_lucasCheck (a := {base}) {names(factors)} (by decide)"
        )
    last_prime = write_blocks(args.output, "PrimeBlock", chunks(primes, 450), "Replay", "A166944Kernel")

    events = ["theorem known0 : Known ⟨2, 4, 2⟩ := initial"]
    for j, (i, value, m, n, after, new_max, d, es, os) in enumerate(steps, 1):
        if d is None:
            call = f"checked_finish (last := {n}) known{j-1}"
            premises = "(by decide) (by decide)"
        else:
            call = f"checked_advance (n := {n}) known{j-1}"
            if d <= m:
                record = "Or.inl (by decide)"
            elif d <= 5:
                record = "Or.inr (Or.inl (by decide))"
            else:
                record = f"Or.inr (Or.inr ⟨by decide, by decide, prime{d}, prime{d-2}⟩)"
            premises = f"(by decide) (by decide) ({record})"
        events.append(
            f"theorem known{j} : Known ⟨{n}, {after}, {new_max}⟩ :=\n"
            f"  {call} {names(es)} {names(os)}\n"
            f"    {premises}"
        )
    last_event = write_blocks(args.output, "ReplayBlock", chunks(events, 160), last_prime, "A166944Kernel")
    _, _, _, n, value, maximum, *_ = steps[-1]
    assert n == args.bound
    (args.output/"KernelResult.lean").write_text(f"""import {last_event}

/-! Consequences of the fully checked recurrence ledger. -/

namespace A166944Kernel

open A166944Replay OeisA166944

theorem certifiedHistory : Known ⟨{n}, {value}, {maximum}⟩ := known{len(steps)}

theorem record_before_bound {{j : ℕ}} (hj : 2 ≤ j) (hbound : j ≤ {n}) :
    RecordClaim j :=
  certifiedHistory.2.2.2.2 j hj hbound

theorem claims_for_record_value {{R : ℕ}} (h5 : 5 < R) (hmax : R ≤ {maximum})
    (hrec : IsDifferenceRecord R) :
    R % 2 = 1 ∧ a (R+1) = 2*R ∧ IsGreaterTwinPrime R := by
  obtain ⟨j, hj2, hjd, hstrict⟩ := hrec
  obtain ⟨k, hk2, hkbound, hkd⟩ := certifiedHistory.2.2.2.1
  change k ≤ {n} at hkbound
  change d k = {maximum} at hkd
  have hjbound : j ≤ {n} := by
    by_contra! h
    have hpre := hstrict k hk2 (hkbound.trans_lt h)
    omega
  have h5' : 5 < d j := by omega
  obtain ⟨halign, hcross, hp⟩ := record_before_bound hj2 hjbound h5' (by simpa [hjd] using hstrict)
  have he : j-1 = R+1 := by omega
  rw [he, hjd] at hcross
  exact ⟨A166944Records.record_odd h5 ⟨j, hj2, hjd, hstrict⟩, hcross, hjd ▸ hp⟩

theorem endpoint_value : a {n} = {value} := certifiedHistory.2.1

end A166944Kernel

#print axioms A166944Kernel.record_before_bound
#print axioms A166944Kernel.claims_for_record_value
#print axioms A166944Kernel.endpoint_value
""")
    print(len(primes), len(steps), n, value, maximum)


if __name__ == "__main__":
    main()
