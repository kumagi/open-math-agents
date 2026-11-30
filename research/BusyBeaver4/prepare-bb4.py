"""Assemble the accepted Busy Beaver 4 reduction proofs at a fixed repository revision."""
import argparse
from pathlib import Path
import re
import subprocess


PIN = "2f316bacabba2164f7e2088e77fe171ea9431056"
PREFIX = "BusyBeaver.BB_4.R2"


def blob(repository, path):
    return subprocess.check_output(["git", "-C", repository, "show", f"{PIN}:{path}"], text=True)


def put(root, module, source):
    path = root.joinpath(*module.split(".")).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source)


def prepare(repository, root):
    for name in [PREFIX, PREFIX+".H1.R1", PREFIX+".H2.R1"]:
        module = "OMAReductions.R_" + name.replace(".", "_")
        put(root, module, blob(repository, f"reductions/{name}.lean"))

    imports = []
    for group in (1, 2):
        for case in (1, 2, 3, 4):
            name = f"{PREFIX}.H{group}.R1.H{case}"
            module = f"BB4Assembly.Group{group}Part{case}"
            source = blob(repository, f"proofs/{name}.lean")
            scope = f"OMA.BB4Assembly.Group{group}Part{case}"
            source = re.sub(r"\bOMA\.BB4H" + str(group) + r"\b", scope, source)
            source = re.sub(r"\bOMA\.BB4Common\b", scope + ".Common", source)
            source, changed = re.subn(r"(?m)^theorem OMA\.solution\b",
                                      f"theorem {scope}.result", source)
            assert changed == 1, name
            put(root, module, source)
            imports.append(f"import {module}")
    special = blob(repository, f"proofs/{PREFIX}.H3.lean")
    special, changed = re.subn(r"(?m)^theorem OMA\.solution\b",
                               "theorem OMA.BB4Assembly.specialCases", special)
    assert changed == 1
    put(root, "BB4Assembly.Special", special)
    imports.append("import BB4Assembly.Special")
    root_text = "\n".join(imports) + """
/-! Assemble the existing independently checked components of reduction R2. -/

namespace OMA.BB4Assembly

theorem writeZeroCase : OMA.R_BusyBeaver_BB_4_R2.H1 :=
  OMA.R_BusyBeaver_BB_4_R2_H1_R1.main Group1Part1.result Group1Part2.result
    Group1Part3.result Group1Part4.result

theorem writeOneCase : OMA.R_BusyBeaver_BB_4_R2.H2 :=
  OMA.R_BusyBeaver_BB_4_R2_H2_R1.main Group2Part1.result Group2Part2.result
    Group2Part3.result Group2Part4.result

theorem four : BusyBeaver.BB 4 = 107 :=
  OMA.R_BusyBeaver_BB_4_R2.main writeZeroCase writeOneCase specialCases

end OMA.BB4Assembly

#print axioms OMA.BB4Assembly.writeZeroCase
#print axioms OMA.BB4Assembly.writeOneCase
#print axioms OMA.BB4Assembly.four
"""
    put(root, "BB4Assembly.Four", root_text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    prepare(args.repository, args.output)
