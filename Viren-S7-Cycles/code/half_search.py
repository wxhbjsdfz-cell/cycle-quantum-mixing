"""Optional candidate search for larger odd cycles on the half-step grid.

An approximate simplex calculation. It makes no assertion about any horizon.
The independent verifier constructs all columns from the adjacency spectrum.
"""

from argparse import ArgumentParser
from pathlib import Path
from time import monotonic

from flint import arb_mat, ctx, fmpq
from grid_search import columns


def near(n, prec, init, extra=4):
    """Search near 5n/8. A failed pivot is inconclusive and should be retried."""
    begin = monotonic()
    ctx.prec = prec
    h = n // 2
    H = (5 * n + 4) // 8
    end = H + extra
    v = columns(n, end, fmpq(1, 2))
    ids = sorted(init)
    if len(set(ids)) != h or ids[-1] >= H:
        raise ValueError("starting basis")
    active = set(ids)
    others = [i for i in range(end + 1) if i not in active]
    u = [sum(row) for row in zip(*(v[i] for i in ids))]
    print("constructed", n, round(monotonic() - begin, 3), flush=True)

    def reset():
        m = arb_mat([v[i] for i in ids]).transpose()
        a = arb_mat([u] + [v[i] for i in others]).transpose()
        return m.solve(a, algorithm="approx").mid()

    d = reset()
    horizon = max(ids)
    total = arb_mat([[1] * h])
    dual = None
    for cnt in range(20000):
        if cnt and cnt % 240 == 0:
            d = reset()
        z = (total * d).mid().entries()[1:]
        pos = [j for j, t in enumerate(others) if z[j] < 1 and t <= horizon]
        if pos:
            j = min(pos, key=z.__getitem__)
        else:
            pos = [j for j, t in enumerate(others) if z[j] < 1]
            if not pos:
                raise ValueError("increase limit")
            j = min(pos, key=others.__getitem__)
            dual = sorted(ids)
            horizon = others[j]
        direct = [d[i, j + 1] for i in range(h)]
        vls = [(d[i, 0] / direct[i], i) for i in range(h) if direct[i] > 0]
        if not vls:
            if not dual:
                raise ValueError("initial prefix too long")
            x = sorted(ids + [others[j]])
            print("RESULT", n, x[-1], H, cnt, round(monotonic() - begin, 2), flush=True)
            return [n] + x + dual
        u0, k = min(vls)
        if u0 < 0:
            raise ValueError("unstable")
        # The entering column will be replaced by the leaving column.
        for i in range(h):
            d[i, j + 1] = int(i == k)
        row = arb_mat([[d[k, a] for a in range(len(others) + 1)]]) / direct[k]
        direct[k] -= 1
        d = (d - arb_mat(h, 1, direct) * row).mid()
        ids[k], others[j] = others[j], ids[k]
    raise ValueError("pivots")


def spread(n):
    h = n // 2
    return [(5 * n // 8 - 3) * i // (h - 1) for i in range(h)]


def main():
    p = ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("sizes", type=int, nargs="+")
    p.add_argument("--bits", type=int, default=1360)
    p.add_argument("--extra", type=int, default=4)
    args = p.parse_args()
    with args.output.open("x", encoding="ascii") as f:
        for n in args.sizes:
            if n % 2 == 0 or n < 33:
                raise ValueError("Use grid_search.py for small lengths. Require odd n >= 33.")
            result = near(n, args.bits, spread(n), args.extra)
            print(*result, file=f, flush=True)


if __name__ == "__main__":
    main()
