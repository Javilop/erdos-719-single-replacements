"""Recheck the theorem signatures, then require a proof failure in each
altered declaration. These are sensitivity tests, not disproofs of the edits."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

formal = Path(__file__).resolve().parents[1] / "formal"
header = """import OneBridge

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α] {D : Finset α → Finset α}
variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
"""
cases = [
    ("five owners", "OneMixed", "mixed4", "card ≤ 4", "card ≤ 5"),
    ("target outside packing", "OneMixed", "mixed4", "nt : T ∉ M", "nt : T ∈ M"),
    ("wrong family for live owners", "OneMixed", "mixed4", "(live M F T).card", "(live F M T).card"),
    ("rank mismatch", "OneTheorem", "single_replacements", "Uniform (r+1) F", "Uniform (r+2) F"),
    ("discard the surcharge", "OneTheorem", "single_replacements", "+ (poor M F).card", "+ 0"),
    ("strict covering inequality", "OneTheorem", "single_replacements", "S.card ≤", "S.card <"),
    ("fifth unisolated owner", "OneTheorem", "single_replacements", "card ≤ 4", "card ≤ 5"),
    ("another selected family", "OneTheorem", "single_replacements", "Selected M F S D", "Selected M F M D"),
    ("wrong face size", "OneTheorem", "single_replacements", "Uniform r C", "Uniform (r+1) C"),
    ("strict extremal inequality", "OneBridge", "erdos_719_single", "D.card ≤", "D.card <"),
    ("wrong edge size", "OneBridge", "erdos_719_single", "H.IsUniform r", "H.IsUniform (r+1)"),
    ("remove selection test", "OneBridge", "erdos_719_single", "SingleTest M (simplices H r)", "True")
]


def run(path, change):
    text = header
    regions = []
    for i, (label, module, name, old, new) in enumerate(cases):
        source = (formal / (module + ".lean")).read_text()
        block = source.split("theorem " + name + " ", 1)[1].split("\n\n", 1)[0]
        if block.count(old) != 1:
            raise ValueError(f"{label} changed upstream")
        body = block.replace(old, new) if change else block
        text += f"\ntheorem control_{i} " + body + "\n"
        last = text.count("\n")
        start = last - body.split(":= by\n", 1)[1].count("\n") - 1
        anchor = text.splitlines()[start - 1].rindex("by")
        regions.append((label, (start, anchor), (last + 1, 0)))
    path.write_text(text + "\nend Sauer.Exchanges.Triples\n")
    cmd = ["lake", "env", "lean", "-j1", str(path.relative_to(formal))]
    result = sp.run(cmd, cwd=formal, text=True, capture_output=True)
    log = result.stdout + result.stderr
    if not change:
        if result.returncode:
            raise RuntimeError(log)
        print(f"Accepted {len(regions)} unchanged copies.", flush=True)
        return
    if result.returncode != 1 or any(term in log.lower() for term in
            ["unknown module", "unknown identifier", "unexpected token", "unexpected end",
             "invalid field", "maximum recursion", "maximum number of heartbeats", "out of memory"]):
        raise RuntimeError(log)
    errors = [(int(x), int(y)) for x, y in re.findall(r"Negative.lean:(\d+):(\d+): error", log)]
    for label, first, last in regions:
        if not any(first <= x < last for x in errors):
            raise RuntimeError(f"No proof error for {label}.\n{log}")
        print(f"Rejected edit to {label} as expected.", flush=True)
    if any(not any(first <= x < last for _, first, last in regions) for x in errors):
        raise RuntimeError(log)


with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"
    run(file, False)
    run(file, True)
