"""Optional search for the integer certificates. Optimization does not certify."""

import argparse
import ctypes
import math
import sys
import time
from pathlib import Path

import numpy as np
from flint import fmpz_mat
from scipy.optimize import linprog


def proper(n):
    small, large = [], []
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            small.append(d)
            if d * d < n:
                large.append(n // d)
    return (small + large[::-1])[:-1]


def baseline(n, divs):
    return [n // math.lcm(d, math.gcd(n, 2)) * math.gcd(n, 2) - math.gcd(n, 2) for d in divs]


def cases():
    for n in range(3, 65536):
        if n == 4:
            continue
        L = (n + 1) // 2 if n % 2 else (n + 2) // 4
        limit = 1024 if n % 3 else (16384 if n % 4 == 0 else 2304)
        if L < limit:
            yield n


def library(path):
    lib = ctypes.CDLL(str(Path(path).resolve()))
    call = lib.orbit_matrix
    call.argtypes = [
        ctypes.c_int,
        ctypes.c_int,
        np.ctypeslib.ndpointer(dtype=np.uint32, flags="C_CONTIGUOUS"),
        np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS"),
    ]
    call.restype = None

    def block(n, d, samples):
        samples = np.ascontiguousarray(samples, dtype=np.uint32)
        a = np.empty((len(samples), d), dtype=np.int64)
        call(n, len(samples), samples, a)
        return a

    return block


def exact(M, h):
    A = fmpz_mat(M.tolist())
    b = fmpz_mat([[-i] for i in h])
    if A.ncols() != A.nrows():
        T = A.transpose()
        try:
            v = (T * A).solve(T * b)
        except ZeroDivisionError:
            return False
    else:
        try:
            v = A.solve(b)
        except ZeroDivisionError:
            return False
    return A * v == b and all(x > 0 for x in v.entries()) and sum(v.entries()) < 124


def search(n, block):
    divs = proper(n)
    h = baseline(n, divs)
    d = len(divs)
    for sz in [max(16, 4 * d + 6), 8 * d + 24, 20 * d + 200]:
        M = block(n, d, np.arange(sz)).T
        scales = np.maximum(1, np.max(np.abs(M), axis=1)).astype(float)
        L = linprog(np.ones(sz), A_eq=M / scales[:, None], b_eq=-np.array(h) / scales)
        if L.success:
            ids = np.flatnonzero(L.x > 1e-10)
            if len(ids) and len(ids) <= d and exact(M[:, ids], h):
                return ids.tolist()
    raise ValueError(f"no certified basis for {n}")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("library")
    p.add_argument("--start", type=int, default=3)
    p.add_argument("--stop", type=int, default=65535)
    p.add_argument("--shard", type=int, default=0)
    p.add_argument("--shards", type=int, default=1)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    block = library(args.library)
    start = time.monotonic()
    with args.output.open("x") as fp:
        i = 0
        for index, n in enumerate(cases()):
            if not (args.start <= n <= args.stop and index % args.shards == args.shard):
                continue
            ids = search(n, block)
            print(n, *ids, file=fp, flush=True)
            i += 1
            if i % 250 == 0:
                print(
                    f"n={n} cases={i} elapsed={time.monotonic() - start:.1f}s",
                    file=sys.stderr,
                    flush=True,
                )
        print(f"cases={i} elapsed={time.monotonic() - start:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
