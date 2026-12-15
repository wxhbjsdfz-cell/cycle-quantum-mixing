"""Discover first horizons on one of two grids. Only grid_check.py is needed to check."""

from argparse import ArgumentParser
from pathlib import Path
from time import monotonic

from flint import arb, arb_mat, ctx, fmpq


def columns(n, limit, step=1):
    """Use a cosine recurrence to construct column vectors. No FFT is needed."""
    h = n // 2
    freq = [2 * arb.cos_pi_fmpq(fmpq(2 * j, n)) for j in range(n)]
    # Each unordered pair r,s contributes to two responses.
    pairs = []
    for r in range(1, h + 1):
        for s in range(r, h + 1):
            if n % 2 == 0 and (r + s) % 2:
                continue
            k = s if (s + r) % 2 == 0 else n - s
            z = (step * (freq[(k - r) // 2] - freq[(k + r) // 2])).cos()
            pairs.append((r - 1, s - 1, 2 * z))
    w = [2 if n % 2 or j == h else 4 for j in range(1, h + 1)]
    b = [1 if n % 2 else 2 * (1 - j % 2) for j in range(1, h + 1)]
    prev = [arb(1) for _ in pairs]
    now = [v / 2 for i, j, v in pairs]
    out = [[arb(n) for _ in range(h)]]
    for t in range(1, limit + 1):
        v = b.copy()
        for k, (i, j, z) in enumerate(pairs):
            c = now[k]
            v[i] += w[j] * c
            if i != j:
                v[j] += w[i] * c
            prev[k], now[k] = c, (z * c - prev[k]).mid()
        out.append([x.mid() for x in v])
    return out


def simplex(n, limit, step=1):
    # Keep u = sum of the first h columns in the current positive cone.
    # Increase the total coefficient, until the objective becomes unbounded.
    # A prefix with all reduced costs nonpositive has a strict separator.
    h = n // 2
    v = columns(n, limit, step)
    ids = list(range(h))
    u = [sum(row) for row in zip(*v[:h])]
    m = arb_mat([u] + v).transpose().mid()
    d = (arb_mat(v[:h]).transpose().inv().mid() * m).mid()
    horizon = h - 1
    attempts = 0
    while attempts < 20000:
        attempts += 1
        if attempts % 64 == 0:
            d = (arb_mat([v[i] for i in ids]).transpose().inv().mid() * m).mid()
        active = set(ids)
        z = (arb_mat([[1] * h]) * d).mid().entries()[1:]
        old = ids.copy()
        enter = None
        for i, x in enumerate(z):
            if i > horizon and enter is not None:
                break
            if i not in active and x < 1:
                if enter is None or x < z[enter]:
                    enter = i
                if i >= horizon:
                    break
        if enter is None:
            raise ValueError(f"increase horizon cap for n={n}")
        if enter > horizon:
            dual = old
            horizon = enter
        direction = [d[i, enter + 1] for i in range(h)]
        candidates = [(d[i, 0] / direction[i], i) for i in range(h) if direction[i] > 0]
        if not candidates:
            return sorted(ids + [enter]), sorted(dual), attempts
        _, leave = min(candidates)
        ids[leave] = enter
        step = arb_mat([[d[leave, j] for j in range(d.ncols())]]) / direction[leave]
        direction[leave] -= 1
        d = (d - arb_mat(h, 1, direction) * step).mid()
    raise RuntimeError("too many pivots")


def main():
    a = ArgumentParser()
    a.add_argument("filename", type=Path)
    a.add_argument("sizes", type=int, nargs="+")
    a.add_argument("--precision", type=int, default=288)
    a.add_argument("--half", action="store_true", help="indices stand for half-integer times")
    args = a.parse_args()
    ctx.prec = args.precision
    with args.filename.open("x") as fp:
        for n in args.sizes:
            if n == 4:
                continue
            start = monotonic()
            if args.half:
                if n % 2 == 0:
                    raise ValueError("odd sizes only for the half-integer sample")
                u, v, it = simplex(n, 5 * n // 8 + 12, fmpq(1, 2))
            else:
                u, v, it = simplex(n, max(18, 3 * n // 2))
            print(n, u[-1], it, round(monotonic() - start, 3), flush=True)
            print(n, *u, *v, file=fp, flush=True)


if __name__ == "__main__":
    main()
