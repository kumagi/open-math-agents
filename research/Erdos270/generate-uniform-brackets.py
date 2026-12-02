"""Build Lean tables of independently checked Farey brackets for every bit prefix."""
from importlib import util
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
spec = util.spec_from_file_location("uniformbrackets", root/"uniform-binary-denominators.py")
search = util.module_from_spec(spec)
spec.loader.exec_module(search)
exact = search.load_file("transcendental-order")


def generate(length, block, out):
    size = 2**length
    q, _, _, _ = search.minimum(length)
    assert size % block == 0
    head = ["import UniformBrackets", "", "/-! Exhaustive Farey certificates for binary prefixes. -/",
            "namespace Erdos270Binary", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
    parts = []
    for offset in range(0, size, block):
        rows = []
        for w in range(offset, offset+block):
            bits = format(w, f"0{length}b")[::-1]
            s, width = exact.independent_bounds(bits)
            _, denom, (a,b,c,d) = search.least_fraction(s,s+width)
            assert denom >= q
            rows.append(f"  ⟨{a},{b},{c},{d}⟩")
        name = f"Uniform{length}Block{offset//block:03d}"
        parts.append(name)
        src = head + [f"private def rows : Array Box := #[", ",\n".join(rows)+"]", "",
            f"private theorem verified : ∀ t : Fin {block}, Valid {length} {q} ({offset}+t.val) rows[t.val]! := by",
            "  decide +kernel", "",
            f"theorem block{length}_{offset} (t : Fin {block}) : ∃ v, Valid {length} {q} ({offset}+t.val) v :=",
            "  ⟨_, verified t⟩", "end Erdos270Binary"]
        (out/(name+".lean")).write_text("\n".join(src)+"\n")
    src = ["import "+n for n in parts] + head[1:]
    src += [f"theorem uniform{length} (bits : ℕ → Bool) {{q : ℕ}} {{z : ℤ}} (hq : 0<q)",
            f"    (hz : (q:ℝ)*Erdos270.series (order bits)=z) : {q}≤q := by",
            f"  apply uniform_bound {length} {q} (by decide) _ bits hq hz", "  intro w hw",
            f"  have hdiv : w/{block} < {len(parts)} := by omega",
            f"  let t : Fin {block} := ⟨w%{block}, Nat.mod_lt _ (by decide)⟩",
            f"  have he : w=(w/{block})*{block}+t.val := by dsimp [t]; omega",
            f"  have select (g : ℕ) (hg : g<{len(parts)}) : ∃ v, Valid {length} {q} (g*{block}+t.val) v := by", "    interval_cases g"]
    for off in range(0,size,block):
        src.append(f"    · exact block{length}_{off} t")
    src += [f"  simpa only [← he] using select (w/{block}) hdiv", f"#print axioms uniform{length}", "end Erdos270Binary"]
    (out/f"Uniform{length}.lean").write_text("\n".join(src)+"\n")


if __name__ == "__main__":
    args = sys.argv[1:]
    out = Path(args[0]); out.mkdir(exist_ok=True)
    for length in map(int, args[1:]):
        generate(length,64,out)
