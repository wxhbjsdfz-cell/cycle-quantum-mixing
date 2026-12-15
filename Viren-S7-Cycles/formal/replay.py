"""Run with lake env python3 replay.py after fetching Mathlib's cache.

Every local module is rebuilt in an empty temporary directory. Dependencies
are read from the pinned Lake environment. No Lean output is scraped to
establish proofs. The log checks guard against unintentional changes to
the list of printed axioms.
"""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FILES = [
    "CycleMixing/" + s
    for s in (
        "Fourier",
        "Moments",
        "Response",
        "Hexagon",
        "Laws",
        "HexagonLaw",
        "TwoTimes",
        "Evolution",
        "Odd",
        "Even",
        "Chirp",
        "Rigidity",
        "Contact",
        "SmallOdd",
        "SevenInt",
        "SevenAngles",
        "SevenBounds",
        "SevenUpper",
        "Seven",
    )
] + ["CycleMixing"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def run(argv, **kw):
    return subprocess.check_output(argv, text=True, **kw).strip()


def check():
    version = run(["lean", "--version"])
    print(version, flush=True)
    require(
        (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1] in version,
        "Wrong Lean version",
    )
    for dep in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        folder = ROOT / ".lake/packages" / dep["name"]
        rev = run(["git", "rev-parse", "HEAD"], cwd=folder)
        require(rev == dep["rev"], dep["name"] + " revision mismatch")
    require(
        set((ROOT / "CycleMixing").glob("*.lean")) == {ROOT / (x + ".lean") for x in FILES[:-1]},
        "source set",
    )
    total = 0
    unique = set()
    with tempfile.TemporaryDirectory(prefix="cycle-replay-") as scratch:
        temp = Path(scratch)
        (temp / "CycleMixing").mkdir()
        env = dict(os.environ)
        env["LEAN_PATH"] = str(temp) + os.pathsep + env["LEAN_PATH"]
        for unit in FILES:
            path = unit + ".lean"
            src = (ROOT / path).read_text(encoding="utf-8")
            require(
                not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", src),
                path + " contains an unexpected declaration or tactic",
            )
            proc = subprocess.run(
                ["lean", "-DwarningAsError=true", "-o", str(temp / (unit + ".olean")), path],
                cwd=ROOT,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                check=False,
            )
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
            require(len(reports) == src.count("#print axioms") > 0, path + " missing output")
            for name, items in reports:
                require({x.strip() for x in items.split(",")} <= ALLOWED, name)
                unique.add(name)
                total += 1
    print(len(FILES), "files checked,", total, "reports,", len(unique), "distinct declarations.")


if __name__ == "__main__":
    check()
