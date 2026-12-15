"""Independent all-case replay via a divisor tree and a FLINT rational solve."""

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "code"))
from discover import baseline, cases, exact, library, proper

EXPECTED = "c96eb1a3e662d03c81331c17b1722d37da4ac87edc30fdd4bd42393e19fab5e6"


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--quick", action="store_true")
    opt = args.parse_args()
    h = hashlib.sha256()
    rows = [
        list(map(int, row.split())) for row in (BASE / "data/orbits.txt").read_text().splitlines()
    ]
    if [r[0] for r in rows] != list(cases()):
        raise ValueError("sizes")
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "scoring.so"
        flag = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                "-fPIC",
                flag,
                str(BASE / "code/libfast.cpp"),
                "-o",
                str(lib),
            ],
            check=True,
        )
        block = library(lib)
        for pos, (n, *seeds) in enumerate(rows):
            if opt.quick and n > 60 and n not in (120, 256, 945, 1260, 5040, 65532):
                continue
            d = proper(n)
            m = block(n, len(d), seeds)
            h.update((" ".join(map(str, [n] + m.ravel().tolist())) + "\n").encode("ascii"))
            if not exact(m.T, baseline(n, d)):
                raise ArithmeticError(n)
            if pos % 1000 == 999:
                print("cycles checked", pos + 1, flush=True)
    if not opt.quick and h.hexdigest() != EXPECTED:
        raise ValueError("integer score digest mismatch")
    print("Verified by FLINT.", "Subset" if opt.quick else "Full", h.hexdigest())


if __name__ == "__main__":
    main()
