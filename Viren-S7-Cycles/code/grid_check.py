"""Certify first grid horizons by independent spectral summation in Arb.

For each n, the first h+1 entries after n are the primal time list.
The last h entries index columns on which to normalize the separating
functional for the prefix excluding the last primal time. h=floor(n/2).
"""

import argparse
import csv
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpq

ROOT = Path(__file__).resolve().parents[1]
SIZES = [3] + list(range(5, 257))
EXTRA = [
    257,
    259,
    261,
    263,
    303,
    305,
    319,
    321,
    337,
    351,
    377,
    383,
    385,
    401,
    415,
    417,
    447,
    449,
    479,
    481,
    511,
    513,
    801,
    1025,
    1537,
    2049,
]


def require(p, msg):
    if not p:
        raise ArithmeticError(msg)


def read(path):
    for row in path.read_text("ascii").splitlines():
        n, *v = map(int, row.split())
        h = n // 2
        require(n >= 3 and n != 4 and len(v) == 2 * h + 1, n)
        p = v[: h + 1]
        d = v[h + 1 :]
        require(p == sorted(set(p)) and d == sorted(set(d)), n)
        require(min(v) >= 0 and d[-1] < p[-1], n)
        yield n, p, d


def responses(n, H, step=1):
    # Independently from the search, use n |U_{j0}|^2 - 1 on sites j=1,...,h.
    # The origin follows by conservation and the other sites by reflection.
    h = n // 2
    z = [arb.cos_pi_fmpq(fmpq(2 * k, n)) for k in range(n)]
    A = arb_mat(
        [
            [(1 if 2 * k in (0, n) else 2) * z[(j * k) % n] for k in range(h + 1)]
            for j in range(1, h + 1)
        ]
    )
    ph = [[(z[k] * 2 * t * step).sin_cos() for t in range(H + 1)] for k in range(h + 1)]
    Y = A * arb_mat([[s for s, c in row] for row in ph])
    X = A * arb_mat([[c for s, c in row] for row in ph])
    return [
        [(X[j, t] * X[j, t] + Y[j, t] * Y[j, t]) / n - 1 for j in range(h)] for t in range(H + 1)
    ]


def check(n, p, d, verbose=False, step=1):
    H = p[-1]
    h = n // 2
    V = responses(n, H, step)
    M = arb_mat([[1] + V[t] for t in p]).transpose()
    target = arb_mat(h + 1, 1, [1] + [0] * h)
    w = M.solve(target)
    require(all(x > 0 for x in w.entries()), ("primal", n))
    require((M * w).contains(target), ("residual", n))
    D = arb_mat([V[t] for t in d])
    normal = D.solve(arb_mat(h, 1, [1] * h))
    y = arb_mat(V[:H]) * normal
    require(all(x > 0 for x in y.entries()), ("dual", n))
    if verbose:
        for t, x in zip(p, w.entries()):
            print(t * step, x.str(24))
    return (
        n,
        H,
        min(float(x.lower()) for x in w.entries()),
        min(float(x.lower()) for x in y.entries()),
    )


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--data", type=Path, default=None)
    args.add_argument("--case", type=int)
    args.add_argument("--bits", type=int, help="override automatic working precision")
    args.add_argument(
        "--extra", action="store_true", help="verify the 26 larger odd half-step cases"
    )
    args.add_argument(
        "--half", action="store_true", help="verify odd cycles on the half-integer grid"
    )
    args = args.parse_args()
    if args.extra:
        require(args.data is None, "use --extra without --data")
        args.half = True
    file = args.data or ROOT / (
        "data/half-extra.txt"
        if args.extra
        else "data/half.txt"
        if args.half
        else "data/integer.txt"
    )
    rows = list(read(file))
    if args.half:
        if args.data is None:
            expected = EXTRA if args.extra else list(range(3, 256, 2))
            require([n for n, p, d in rows] == expected, "half-step size list")
            for n, p, d in rows:
                require(p[-1] == (5 * n + 4) // 8, ("rounded value", n))
        require(all(n % 2 for n, _, _ in rows), "odd sizes expected")
    elif file == ROOT / "data/integer.txt":
        require([n for n, p, d in rows] == SIZES, "size list")
        with (ROOT / "data/horizons.csv").open(encoding="ascii", newline="") as f:
            reader = csv.reader(f)
            require(next(reader) == ["n", "first_integer_horizon", "atoms"], "CSV header")
            require(
                [tuple(map(int, row)) for row in reader]
                == [(n, p[-1], len(p)) for n, p, d in rows],
                "CSV contents",
            )
    if args.case is not None:
        rows = [v for v in rows if v[0] == args.case]
    require(bool(rows), "no certificates")
    print("n horizon_index min_weight min_dual bits (decimals rounded for display)")
    for row in rows:
        length = row[0]
        prec = (
            (3200 if length >= 2049 else 2550 if length >= 1537 else 1552 if length >= 257 else 768)
            if args.half
            else 384
        )
        ctx.prec = args.bits or prec
        n, H, m, s = check(*row, verbose=args.case is not None, step=fmpq(1, 2) if args.half else 1)
        print(n, H, f"{m:.9g}", f"{s:.9g}", ctx.prec, flush=True)
    print("Verified", len(rows), "half-step" if args.half else "integer", "horizons.")


if __name__ == "__main__":
    main()
