"""Exact finite part of the proof. Python 3.10+, C++17, no package dependencies."""

from __future__ import annotations

import argparse
import hashlib
import math
import os
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/orbits.txt"
MASK = (1 << 64) - 1


def require(test, reason):
    if not test:
        raise ValueError(reason)


def needed(n):
    # Match the three cutoffs in the paper. n=4 is the exceptional analytic case.
    logical_n = n if n % 2 else n // 2
    dim = (logical_n + 1) // 2
    if n % 3:
        return dim < 32**2
    if n % 4:
        return dim < 48**2
    return dim < 128**2


def divisors(n):
    a = []
    b = []
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            a.append(d)
            if d * d < n:
                b.append(n // d)
    return (a + b[::-1])[:-1]


def load():
    rows = []
    for line in DATA.read_text("ascii").splitlines():
        n, *ids = map(int, line.split())
        require(ids and ids == sorted(set(ids)) and 0 <= ids[0] <= ids[-1] < 2**32, n)
        require(len(ids) <= len(divisors(n)), n)
        rows.append((n, ids))
    expected = [n for n in range(3, 4 * 128**2) if n != 4 and needed(n)]
    require([n for n, _ in rows] == expected, "finite set missing, repeated or extended")
    return rows


def permute(x):
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK
    return x ^ (x >> 31)


def phases(n, j):
    key = permute(n * 2**32 + j)
    a = [(permute((key + (i + 1) * 0x9E3779B97F4A7C15) & MASK) % 2**32) % 6 for i in range(n)]
    m = n
    for p in range(2, n + 1):
        if m % p:
            continue
        a = [v - a[i - n // p] for i, v in enumerate(a)]
        while m % p == 0:
            m //= p
        if m == 1:
            break
    return [(v + a[-i]) % 6 for i, v in enumerate(a)]


def slow_scores(n, j):
    idx = phases(n, j)
    x = (1, 0, -1, -1, 0, 1)
    y = (0, 1, 1, 0, -1, -1)
    row = []
    for d in divisors(n):
        a = [0] * d
        b = [0] * d
        for k, u in enumerate(idx):
            a[k % d] += x[u]
            b[k % d] += y[u]
        row.append(sum(r * r + r * s + s * s for r, s in zip(a, b)) - n)
    return row


def eliminate(matrix, target):
    """Rectangular Bareiss elimination. Return a positive integer vector and denominator."""
    a = [row + [t] for row, t in zip(matrix, target)]
    height = len(a)
    width = len(a[0]) - 1
    prev = 1
    for k in range(width):
        pivot = next((i for i in range(k, height) if a[i][k]), None)
        require(pivot is not None, "dependent columns")
        a[k], a[pivot] = a[pivot], a[k]
        row = a[k]
        p = row[k]
        for i in range(k + 1, height):
            u = a[i]
            c = u[k]
            for j in range(k + 1, width + 1):
                u[j] = (u[j] * p - c * row[j]) // prev
        prev = p
    # A final exact substitution checks every row, including nonpivot rows.
    denom = abs(prev)
    w = [0] * width
    for i in reversed(range(width)):
        w[i] = (a[i][-1] * denom - sum(a[i][j] * w[j] for j in range(i + 1, width))) // a[i][i]
    return w, denom


def baseline(n):
    # Count equal-eigenvalue pairs (j,-j) with j=-j excluded.
    return [math.gcd(d, 2) * (n // d) - math.gcd(n, 2) for d in divisors(n)]


def verify_row(n, ids, scores):
    b = [-x for x in baseline(n)]
    d = len(b)
    require(len(scores) == d * len(ids), f"wrong number of scores at {n}")
    M = [scores[r::d] for r in range(d)]
    w, den = eliminate(M, b)
    require(den > 0 and min(w) > 0, f"nonpositive weight at {n}")
    require(125 * den > den + sum(w), f"insufficient Haar margin at {n}")
    for r, u in enumerate(M):
        require(sum(x * y for x, y in zip(w, u)) == b[r] * den, f"failed integer equation {(n, r)}")
    return w, den


def replay(rows, lines, extra):
    digest = hashlib.sha256()
    total = 0
    maxbits = 0
    maxd = 0
    lowest = (1, 1, 0)
    for n, ids in rows:
        n1, *v = map(int, next(lines).split())
        require(n == n1, "wrong order")
        if extra and (n <= 48 or n in (120, 210, 256, 512, 945, 1260, 5040, 65532)):
            require(v == [x for j in ids for x in slow_scores(n, j)], f"score discrepancy {n}")
        w, den = verify_row(n, ids, v)
        s = sum(w) + den
        if den * lowest[1] < lowest[0] * s:
            lowest = (den, s, n)
        maxbits = max(maxbits, s.bit_length())
        maxd = max(maxd, len(ids))
        total += len(ids)
        digest.update((" ".join(map(str, [n] + v)) + "\n").encode("ascii"))
    require(next(lines, None) is None, "extra rows")
    print(f"{len(rows)} cycles / {total} samples / max support {maxd} / max integer bits {maxbits}")
    print(f"min saved Haar fraction {lowest[0] / lowest[1]:.12g} at n={lowest[2]}")
    print("scores SHA256", digest.hexdigest())


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--quick", action="store_true", help="small sample only")
    p.add_argument("--python-only", action="store_true", help="skip the C++ accelerator")
    p.add_argument("--case", type=int, help="one n in the finite set")
    args = p.parse_args()
    start = time.monotonic()
    rows = load()
    if args.case is not None:
        rows = [z for z in rows if z[0] == args.case]
        require(rows, "n is outside the certificate set")
    elif args.quick:
        rows = [z for z in rows if z[0] <= 100 or z[0] in (120, 210, 512, 945, 1260, 5040, 65532)]
    with tempfile.TemporaryDirectory() as name:
        if args.python_only:
            lines = (
                " ".join(map(str, [n] + [x for i in ids for x in slow_scores(n, i)]))
                for n, ids in rows
            )
            replay(rows, lines, False)
        else:
            exe = Path(name) / "scores"
            src = Path(__file__).with_name("reference.cpp")
            subprocess.run(
                [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", str(src), "-o", str(exe)],
                check=True,
            )
            data = "".join(" ".join(map(str, [n] + i)) + "\n" for n, i in rows)
            with tempfile.TemporaryFile("w+", encoding="ascii") as f:
                subprocess.run([str(exe)], input=data, text=True, stdout=f, check=True)
                f.seek(0)
                replay(rows, iter(f), True)
    status = "Subset" if args.quick or args.case else "Full finite part"
    print(f"{status} verified in {time.monotonic() - start:.1f} s.")


if __name__ == "__main__":
    main()
