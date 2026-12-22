"""Compare the declarations of the library with AxiomAudit.lean and with the paper.

Usage: lake env lean scripts/EnvironmentInventory.lean | python3 scripts/declaration_inventory.py [--write]
With --write, AxiomAudit.lean is regenerated from the compiled environment.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "GammaKaltonWeis"


def main():
    decls = [line.split()[1:] for line in sys.stdin if line.startswith("DECL ")]
    if "--write" in sys.argv:
        out, last = [f"import {LIB}\n"], None
        for mod, name in decls:
            if mod != last:
                out.append(f"\n-- {mod.split('.')[-1]} ({sum(m == mod for m, _ in decls)} declarations)\n")
                last = mod
            out.append(f"#print axioms {name}\n")
        (ROOT / "AxiomAudit.lean").write_text("".join(out))
    env = [n for _, n in decls]
    audit = re.findall(r"^#print axioms (\S+)", (ROOT / "AxiomAudit.lean").read_text(), re.M)
    text = "\n".join(p.read_text() for p in (ROOT / "paper").glob("*.tex"))
    paper = {n for n in re.findall(r"\\lean\{([^}#]+)\}", text) if n != LIB}
    print("environment:", len(env), "audit:", len(audit), "paper:", len(paper))
    print("not in paper:", sorted(set(env) - paper), "unknown in paper:", sorted(paper - set(env)))
    ok = len(env) > 0 and set(env) == set(audit) == paper and len(env) == len(audit) == len(set(env))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
