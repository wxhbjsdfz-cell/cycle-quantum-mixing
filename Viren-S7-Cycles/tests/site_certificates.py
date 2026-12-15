"""Independent enclosure replay of Paper V using sites, not the folded Fourier equations.

Reads the input tables directly. No code from the main verifier is imported.
Uses an interval Jacobian, then checks signs between the atoms and curvature
near the atoms. Run without arguments for every listed system.
"""

import csv
import sys
from itertools import pairwise
from math import factorial
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

DATA = Path(__file__).resolve().parents[1] / "data"


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def outputs(n, kind, indices, x):
    if kind == "first":
        free = (n + 1) // 4
        times = ([arb(0)] if n % 4 == 1 else []) + x[:free]
    elif kind == "equal":
        times = x
        free = len(times)
    elif kind == "step":
        times = [x[0] * j for j in indices]
        free = 1
    else:
        check(kind == "shift", "kind")
        times = [x[0] + j for j in indices]
        free = 1
    weights = (
        [arb(1) / len(times)] * len(times)
        if kind == "equal"
        else x[free:] + [arb(1) - sum(x[free:])]
    )
    check(
        len(times) == len(weights)
        and times[0] >= 0
        and all(u > 0 for u in weights)
        and all(a < b for a, b in pairwise(times)),
        "probabilities",
    )
    return times, weights, free


def equations(n, kind, ticks):
    h = n // 2
    C = [(arb(2 * j) / n).cos_pi() for j in range(n)]
    H = arb_mat(
        [[C[i * j % n] * (2 if j else 1) for j in range(h + 1)] for i in range(h + 1)]
    )

    def evaluate(x):
        t, w, r = outputs(n, kind, ticks, x)
        k = len(t)
        # Four real blocks give the amplitudes and their derivatives.
        B = []
        for j in range(h + 1):
            a = 2 * C[j]
            trig = [(a * v).sin_cos() for v in t]
            B.append(
                [v for _, v in trig]
                + [u for u, _ in trig]
                + [-a * u for u, _ in trig]
                + [a * v for _, v in trig]
            )
        blocks = (H * arb_mat(B)).tolist()
        f = []
        D = []
        for row in blocks[1:]:
            v = [(row[i] * row[i] + row[k + i] * row[k + i]) / n - 1 for i in range(k)]
            dv = [
                2 * w[i] * (row[i] * row[2 * k + i] + row[k + i] * row[3 * k + i]) / n
                for i in range(k)
            ]
            f.append(sum(a * b for a, b in zip(v, w)))
            if kind == "step":
                cols = [sum(a * b for a, b in zip(dv, ticks))]
            elif kind == "shift":
                cols = [sum(dv)]
            else:
                cols = dv[-r:]
            if kind != "equal":
                cols.extend(u - v[-1] for u in v[:-1])
            D.append(cols)
        return arb_mat(h, 1, f), arb_mat(D), t, w, r, blocks

    return C, evaluate


def positive(Q, a, b, err, depth=0):
    lo = Q(a.union(b))
    if lo > err:
        return 1
    check(depth < 18 and not lo < 0, ("sign", depth, lo.str(5)))
    m = (a + b) / 2
    return positive(Q, a, m, err, depth + 1) + positive(Q, m, b, err, depth + 1)


def check_between(n, C, y, t):
    h = n // 2
    order = 3 * n + 40
    # P_j = n p_j - 1 = 2 sum_r cos(2 pi j r / n) S_r.
    a = [
        2 * sum(y[i - 1] * C[i * j % n] for i in range(1, h + 1))
        for j in range(1, h + 1)
    ]
    # Power sums of (2 sin(pi j/n))^2 = 2-2C_j.
    v = [2 - 2 * C[j] for j in range(1, h + 1)]
    z = [arb(1)] * h
    coeffs = [sum(a)]
    for j in range(1, order + 1):
        z = [u * v0 for u, v0 in zip(z, v)]
        coeffs.append(
            (-1) ** j
            * 2
            * sum(z)
            * sum(b * s for b, s in zip(a, z))
            / (n * factorial(2 * j))
        )
    Q = arb_poly(coeffs)
    top = (t[-1] + 1) ** 2
    check(top > 1 and 32 * top < (2 * order) ** 2, "tail")
    err = (
        4
        * sum(abs(u) for u in a)
        * (order + 1) ** 2
        * (16 * top) ** (order + 1)
        / factorial(2 * order + 2)
    ).upper()
    leaves = 0
    end = arb(0)

    def test(poly, lo, hi):
        centre = ((lo + hi) / 2).mid()
        V = poly(arb_poly([centre, 1]))
        return positive(V, (lo - centre).lower(), (hi - centre).upper(), err)

    for i, tj in enumerate(t):
        # Endpoints in z=t^2. A controlled piece surrounds each known zero.
        at_zero = tj.is_zero()
        r = arb(1) / 32
        check(at_zero or tj > r, "left endpoint")
        right = ((tj + r) ** 2).upper()
        left = arb(0) if at_zero else ((tj - r) ** 2).lower()
        check(right < top and (at_zero or left > end), "interval cover")
        if not at_zero:
            leaves += test(Q, end, left)
        if i == len(t) - 1:
            mode = -Q.derivative()
        elif at_zero:
            mode = Q.derivative()
        else:
            mode = Q.derivative().derivative()
        leaves += test(mode, left, right)
        end = right
    return leaves


def check_noise(n, amplitudes, t, w, dual, rec):
    """Use U' = i A U and U'' = -A^2 U with actual site neighbors."""
    k = len(t)
    raw = arb_mat(n // 2, k)

    def position(j):
        return amplitudes[min(j % n, (-j) % n)]

    for j in range(1, n // 2 + 1):
        u = position(j)
        left, right = position(j - 1), position(j + 1)
        ll, rr = position(j - 2), position(j + 2)
        for i in range(k):
            val = arb(0)
            for a in (i, i + k):
                d = left[a] + right[a]
                val += d * d - u[a] * (2 * u[a] + ll[a] + rr[a])
            raw[j - 1, i] = 2 * val / n
    second = (arb_mat([dual]) * raw).entries()
    weighted = [x * a / w[-1] for x, a in zip(second, w)]
    first = weighted[0] if t[0].is_zero() else arb(0)
    combined = sum(weighted)
    diff = t[-1] * (combined + first) - 1
    check(combined > 0 and (first > 0 if n % 4 == 1 else first.is_zero()), "cost")
    check((diff < 0 if n % 4 == 1 else diff > 0), "sign")
    check(2 * abs(diff) * (arb(n) / 2).exp() > 1, "lower")
    check(abs(diff) * (arb(n) * 2 / 5).exp() < 2, "upper")
    for key, val in zip(("kappa", "zeta", "residual"), [combined / 2, first / 2, diff]):
        if val.is_zero():
            check(rec[key] == "0", "zero cost")
        else:
            check(abs(val / arb(rec[key]) - 1) * 10**18 < 1, (key, n))


def verify(n, kind, ticks, ints, row, noise=None):
    h = n // 2
    ctx.prec = 6 * n + 288
    check(len(ints) == h and n == 2 * h + 1 and h > 0, "shape")
    x = [arb(v) * arb(2) ** (-4 * n - 144) for v in ints]
    check(all(v.is_exact() for v in x), "centre")
    rad = arb(2) ** (-4 * n - 96)
    C, fun = equations(n, kind, ticks)
    f, J, _, _, _, _ = fun(x)
    _, B, t, w, r, amplitudes = fun([a + arb(0, rad) for a in x])
    check(all(z.is_finite() for M in (f, J, B) for z in M.entries()), "finite balls")
    R = J.inv().mid()
    eye = arb_mat([[int(i == j) for j in range(h)] for i in range(h)])
    err = eye - R * B
    check(all(sum(abs(z) for z in u) < arb(1) / 2 for u in err.tolist()), "contraction")
    check(all(abs(v) < rad / 3 for v in (R * f).entries()), "displacement")
    if kind != "first":
        return 0
    target = arb_mat(h, 1, [-w[-1] if i == r - 1 else 0 for i in range(h)])
    # Precondition before solving the interval system to limit dependency inflation.
    y = (R.transpose() * (R * B).transpose().solve(target)).entries()
    g = [arb(0)] + [n * val / 2 for val in y]
    ip, im = int(row["plus"]), int(row["minus"])
    check(all(u < g[ip] for i, u in enumerate(g) if i != ip), "peak")
    check(all(u > g[im] for i, u in enumerate(g) if i != im), "trough")
    rate = w[-1] / (g[ip] - g[im])
    check(abs(rate / arb(row["slope"]) - 1) * 10**18 < 1, "slope")
    check(abs(t[-1] / arb(row["T"]) - 1) * 10**18 < 1, "time")
    check_noise(n, amplitudes, t, w, y, noise)
    return check_between(n, C, y, t)


def main(only):
    with (DATA / "deadlines.csv").open(encoding="ascii") as stream:
        table = {int(rec["n"]): rec for rec in csv.DictReader(stream)}
    with (DATA / "jitter.csv").open(encoding="ascii") as stream:
        noise = {int(rec["n"]): rec for rec in csv.DictReader(stream)}
    check(sorted(table) == sorted(noise), "noise order")
    cases = {}
    for path in sorted(DATA.glob("odd-*.txt")):
        for line in path.read_text("ascii").splitlines():
            n, *ints = map(int, line.split())
            check(n not in cases, "duplicate")
            cases[n] = ints
    check(sorted(cases) == sorted(table) == list(range(3, 258, 2)), "orders")
    check(set(only) <= set(cases), "selection")
    total = 0
    for n in only or sorted(cases):
        number = verify(n, "first", [], cases[n], table[n], noise[n])
        total += number
        print(n, number, flush=True)
    masks = set()
    for line in (DATA / "clocks.txt").read_text("ascii").splitlines():
        num, kind, *v = line.split()
        n = int(num)
        if only and n not in only:
            continue
        v = list(map(int, v))
        verify(n, kind, v[: -(n // 2)], v[-(n // 2) :], None)
        masks.add((n, kind))
    if not only:
        check(len(masks) == 30, "clock list")
    print("Site evolution confirms the jitter coefficients and residuals.")
    print(
        "Site-based contractions and signs passed.",
        len(only or cases),
        "deadlines,",
        len(masks),
        "clock cases,",
        total,
        "subintervals.",
    )


if __name__ == "__main__":
    main(list(map(int, sys.argv[1:])))
