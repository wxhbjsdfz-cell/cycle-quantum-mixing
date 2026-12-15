"""Arb certificates for sparse root systems and the first continuous deadline.

See the fifth paper for the definitions and the analytic error estimates.
All acceptance tests use exact integers or Arb balls. The point at the centre
of each Newton cube has a common dyadic denominator 2**(4*n+144).
"""

import argparse
import csv
from functools import reduce
from itertools import pairwise
from math import comb, factorial
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

DATA = Path(__file__).resolve().parents[1] / "data"
BLOCKS = ((3, 161), (163, 215), (217, 257))


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def dimension(n, kind):
    h = n // 2
    if kind == "first":
        k = h // 2 + 1
        return k, h + 1 - k
    if kind == "equal":
        return h, h
    if kind in {"step", "shift"}:
        return h, 1
    raise ValueError(kind)


def response(n):
    """Unordered sine pairs. Return all h normalized modes and their time derivatives."""
    h = n // 2
    s = [(arb(j) / n).sin_pi() for j in range(1, h + 1)]
    gaps = [4 * a * b for i, a in enumerate(s) for b in s[: i + 1]]
    ids = [
        [max(i, j) * (max(i, j) + 1) // 2 + min(i, j) for i in range(h)]
        for j in range(h)
    ]

    def evaluate(t):
        if t.is_zero():
            return [arb(1)] * h, [arb(0)] * h
        y, z = [], []
        for v in gaps:
            u, c = (v * t).sin_cos()
            y.append(c)
            z.append(u * v)
        return (
            [(1 + 2 * sum(y[j] for j in row)) / n for row in ids],
            [-2 * sum(z[j] for j in row) / n for row in ids],
        )

    return evaluate


def unpack(n, kind, ticks, x):
    k, s = dimension(n, kind)
    if kind == "step":
        t = [j * x[0] for j in ticks]
    elif kind == "shift":
        t = [j + x[0] for j in ticks]
    else:
        t = [arb(0)] * (k - s) + x[:s]
    if kind == "equal":
        w = [arb(1) / k] * k
    else:
        w = x[s:] + [1 - sum(x[s:], arb(0))]
    return t, w


def system(n, kind, ticks, x, evaluate):
    k, s = dimension(n, kind)
    t, w = unpack(n, kind, ticks, x)
    B, V = zip(*(evaluate(u) for u in t))
    f = arb_mat(B).transpose() * arb_mat(k, 1, w)
    if kind in {"step", "shift"}:
        cols = [
            (
                arb_mat(V).transpose()
                * arb_mat(
                    k, 1, [wi * j if kind == "step" else wi for j, wi in zip(ticks, w)]
                )
            ).entries()
        ]
    else:
        cols = [[v * wi for v in row] for row, wi in zip(V[-s:], w[-s:])]
    if kind != "equal":
        cols.extend([a - b for a, b in zip(row, B[-1])] for row in B[:-1])
    return f, arb_mat(cols).transpose()


def certify(n, kind, ticks, integers):
    """Contract the Newton map with derivative frozen at the supplied centre."""
    require(n % 2 == 1 and n >= 3 and n <= 257, "order")
    h = n // 2
    k, s = dimension(n, kind)
    ctx.prec = 6 * n + 240
    require(len(integers) == h and all(type(a) is int for a in integers), "dimension")
    if kind in {"step", "shift"}:
        require(
            len(ticks) == k
            and all(type(a) is int for a in ticks)
            and ticks == sorted(set(ticks))
            and ticks[0] >= int(kind == "step"),
            "ticks",
        )
    else:
        require(not ticks, "unexpected ticks")
    x = [arb(y) / (1 << (4 * n + 144)) for y in integers]
    require(all(v.is_exact() for v in x), "dyadic centre")
    r = arb(2) ** (-4 * n - 96)
    box = [a + arb(0, r) for a in x]
    t, w = unpack(n, kind, ticks, box)
    require(
        len(t) == len(w) == k
        and all(a > 0 for a in w)
        and t[0] >= 0
        and all(a < b for a, b in pairwise(t)),
        "law",
    )
    if kind == "shift":
        require(box[0] > 0 and box[0] < 1, "shift")
    if kind == "first":
        require(t[k - s] > 0, "interior contact")
    f, J = system(n, kind, ticks, x, response(n))
    W = J.inv()
    require(
        all(u.is_finite() for matrix in (f, J, W) for u in matrix.entries()),
        "finite balls",
    )
    eta = max(u.abs_upper() for u in (W * f).entries())
    O = max(sum(abs(a) for a in row).abs_upper() for row in W.tolist())
    speed = ticks[-1] if kind == "step" else 1
    q = O * (24 * k * speed**2) * r
    require(q < arb("0.25") and eta < r / 4, ("Newton", n, kind))
    result = {
        "t": t,
        "w": w,
        "radius": r,
        "eta_ratio": eta / r,
        "q": q,
        "norm": O,
        "x": box,
    }
    if kind == "first":
        # The norm of the change of the inverse is <= ||W||_inf q/(1-q).
        # Bound every entry by the full row-sum norm, then use the true
        # last weight (enclosed in w[-1]) to impose derivative -1 at T.
        error = arb(0, (2 * q * O).abs_upper())
        result["dual"] = [-w[-1] * (W[s - 1, j] + error) for j in range(h)]
    return result


def polynomial(n, t, c):
    """Taylor polynomial in z=t^2. E controls orders zero, one and two."""
    h = n // 2
    K = 5 * n // 2 + 48
    U = (t[-1] ** 2).upper()
    C = sum(abs(x) for x in c).abs_upper()
    X = [(arb(j) / n).sin_pi() ** 2 for j in range(1, h + 1)]
    y = c[:]
    P = [sum(y)]
    fac = arb(1)
    for l in range(1, K + 1):
        y = [a * b for a, b in zip(X, y)]
        cost = comb(2 * l, l) + sum(
            2 * (-1) ** j * comb(2 * l, l - j * n) for j in range(1, l // n + 1)
        )
        fac *= -arb(4) / ((2 * l - 1) * (2 * l))
        P.append(sum(y) * fac * cost)
    require(U > 0 and 32 * U < (2 * K) ** 2, "tail ratio")
    E = 2 * (K + 1) ** 2 * C * (16 * U) ** (K + 1) / factorial(2 * K + 2)
    return arb_poly(P), (E * (1 + 1 / U + 1 / U**2)).abs_upper()


def positive(A, left, right, E, level=0):
    """Cover a whole interval, using overlapping endpoints after rounding."""
    val = A(left.union(right))
    if val > E:
        margin = (val.abs_lower() - E).lower()
        require(margin > 0, "positive margin")
        return 1, margin
    require(level < 16 and not val < 0, "inconclusive factor sign")
    mid = (left + right) / 2
    a, b = positive(A, left, mid, E, level + 1)
    c, d = positive(A, mid, right, E, level + 1)
    return a + c, min(b, d)


def contacts(n, result):
    """Divide at a true contact using its exact order of vanishing as proved in the text."""
    t, c = result["t"], result["dual"]
    P, E = polynomial(n, t, c)
    sizes = []
    curvature = []
    for j, u in enumerate(t):
        z = u**2
        Q = P(arb_poly([z, 1]))
        # H(t) = G(t^2), so H'' = 2 G' + 4 t^2 G''. The translated
        # polynomial has Q[2] = P''(z)/2. The derivative remainders
        # throughout the interval use the same rigorous bound E.
        curvature.append(
            2 * Q[1] + 8 * z * Q[2] + arb(0, ((2 + 4 * z) * E).abs_upper())
        )
        left = arb(0) if not j else (t[j - 1] ** 2 + z) / 2
        right = z if j == len(t) - 1 else (t[j + 1] ** 2 + z) / 2
        m = 1 if (j == len(t) - 1 or (j == 0 and u.is_zero())) else 2
        require(Q.length() > m, "polynomial degree")
        A = arb_poly(Q.coeffs()[m:]) * (-1 if j == len(t) - 1 else 1)
        sizes.append(positive(A, (left - z).lower(), (right - z).upper(), E))
    # The sites j and -j are one class. Compute the only two extremal classes.
    h = n // 2
    cos = [(arb(2 * l) / n).cos_pi() for l in range(n)]
    a = [sum(c[r - 1] * cos[r * j % n] for r in range(1, h + 1)) for j in range(h + 1)]
    plus = max(range(h + 1), key=lambda j: a[j].mid())
    minus = min(range(h + 1), key=lambda j: a[j].mid())
    require(all(plus == j or a[plus] > v for j, v in enumerate(a)), "maximum")
    require(all(minus == j or a[minus] < v for j, v in enumerate(a)), "minimum")
    rate = result["w"][-1] / (a[plus] - a[minus])
    require(rate > 0, "rate")
    w = result["w"]
    half = 2 * w[-1]
    kappa = sum(wi * u for wi, u in zip(w, curvature)) / half
    zeta = w[0] * curvature[0] / half if t[0].is_zero() else arb(0)
    residual = 2 * t[-1] * (kappa + zeta) - 1
    require(kappa > 0 and (zeta > 0 if n % 4 == 1 else zeta.is_zero()), "jitter cost")
    require((-1) ** (h + 1) * residual > 0, "alternating residual")
    require(
        (-arb(n) / 2).exp() / 2 < abs(residual) < 2 * (-arb(2 * n) / 5).exp(),
        "finite residual bounds",
    )
    result.update(
        {
            "tail": E,
            "leaves": sum(s for s, _ in sizes),
            "margin": min(m for _, m in sizes),
            "plus": plus,
            "minus": minus,
            "rate": rate,
            "kappa": kappa,
            "zeta": zeta,
            "residual": residual,
        }
    )


def load_centres():
    out = {}
    for l, r in BLOCKS:
        path = DATA / f"odd-{l:03d}-{r:03d}.txt"
        rows = path.read_text("ascii").splitlines()
        require(len(rows) == (r - l) // 2 + 1, "length list")
        for j, row in enumerate(rows):
            n, *x = map(int, row.split())
            require(n == l + 2 * j and n not in out, "length order")
            out[n] = x
    require(sorted(out) == list(range(3, 258, 2)), "coverage")
    return out


def matches(a, text):
    if a.is_zero():
        return text == "0"
    b = arb(text)
    return abs(b - a) * 10**18 < abs(a)


def run(orders):
    raw = load_centres()
    with (DATA / "deadlines.csv").open(encoding="ascii") as f:
        table = list(csv.DictReader(f))
    require([int(row["n"]) for row in table] == list(raw), "table order")
    with (DATA / "jitter.csv").open(encoding="ascii") as f:
        jitter = list(csv.DictReader(f))
    require([int(row["n"]) for row in jitter] == list(raw), "jitter order")
    total = 0
    minima = []
    for n in orders:
        out = certify(n, "first", [], raw[n])
        contacts(n, out)
        row = table[n // 2 - 1]
        for key in ("kappa", "zeta", "residual"):
            require(matches(out[key], jitter[n // 2 - 1][key]), ("jitter", n, key))
        t, w = out["t"], out["w"]
        require(
            len(t) == int(row["atoms"])
            and out["plus"] == int(row["plus"])
            and out["minus"] == int(row["minus"]),
            "site or support mismatch",
        )
        for key, a in (
            ("T", t[-1]),
            ("4T/n", 4 * t[-1] / n),
            ("slope", out["rate"]),
            ("least_weight", reduce(arb.min, w)),
        ):
            require(matches(a, row[key]), ("table", n, key))
        require(
            out["norm"] < 10**41
            and out["q"] < arb(10) ** -20
            and out["eta_ratio"] < arb(10) ** -8
            and out["margin"] > arb(10) ** -25,
            "margin",
        )
        total += out["leaves"]
        minima.append(out["margin"])
        print(
            n,
            len(t),
            t[-1].str(14),
            out["leaves"],
            out["plus"],
            out["minus"],
            out["rate"].str(7),
            flush=True,
        )
    print(
        "Jitter coefficients and signed residuals checked for", len(orders), "orders."
    )
    print(
        "Certified",
        len(orders),
        "unique first deadlines.",
        total,
        "factor intervals. Least lower bound",
        min(minima).str(6),
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int, nargs="*", help="one or more odd lengths 3 to 257")
    args = p.parse_args()
    run(args.n or list(range(3, 258, 2)))


if __name__ == "__main__":
    main()
