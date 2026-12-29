#!/usr/bin/env python3
"""Check that PalomarChallenge.lean and PalomarSolution.lean declare identical definitions and
theorem statements, by comparing fully elaborated output (pp.all) from Lean itself."""
import json, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent / "lean"
lake = sys.argv[1] if len(sys.argv) > 1 else "lake"
cfg = json.loads((root / "comparator_optimal_exponent.json").read_text())
ns = "PalomarOptimalExponent."
defs = [ns + d for d in re.findall(r"^def (\w+)", (root / "PalomarChallenge.lean").read_text(), re.M)]


def dump(module):
    src = f"import {module}\nset_option pp.all true\nset_option pp.maxSteps 1000000\n"
    src += "".join(f"#print {d}\n" for d in defs)
    src += "".join(f"#check @{t}\n" for t in cfg["theorem_names"])
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(src)
    out = subprocess.run([lake, "env", "lean", f.name], cwd=root, capture_output=True, text=True)
    pathlib.Path(f.name).unlink()
    if out.returncode:
        sys.exit(out.stdout + out.stderr)
    return out.stdout


a, b = dump(cfg["challenge_module"]), dump(cfg["solution_module"])
if a != b or not a:
    sys.exit("MISMATCH between challenge and solution")
print(f"identical: {len(defs)} definitions, {len(cfg['theorem_names'])} theorem statements, "
      f"{len(a)} characters of elaborated text")
