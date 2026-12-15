"""Exact prefix tests for fine clocks and bounds on the overshoot constant.

All input is in data. Intervals use Arb. For a separate proof of each
finite prefix using only rational arithmetic, see tests/mesh_integer.py.
"""

import csv
from pathlib import Path

from contacts import certify, load_centres, polynomial, require, response
from flint import arb, arb_mat, arb_poly, ctx

DATA = Path(__file__).resolve().parents[1] / "data"


def prefix(n, q, b, c, naive, basis, times):
    """Check the response simplex and the dual test on every preceding tick."""
    h = n // 2
    ctx.prec = 320
    require(
        n % 2 == 1
        and n >= 3
        and q > 0
        and b >= c >= 0
        and basis == sorted(set(basis))
        and len(basis) == h + 1
        and basis[0] >= 0,
        "input",
    )
    target = q * times[-1] - arb(b) / 2
    require(naive - 1 < target < naive <= basis[-1] <= naive + 1, "naive ceiling")
    evaluate = response(n)

    def column(j):
        x = evaluate(arb(2 * j + b - c) / (2 * q))[0]
        if c:
            y = evaluate(arb(2 * j + b + c) / (2 * q))[0]
            x = [(u + v) / 2 for u, v in zip(x, y)]
        return x + [arb(1)]

    rows = arb_mat([column(j) for j in basis])
    inverse = rows.transpose().inv()
    require(all(v.is_finite() for v in inverse.entries()), "invertibility")
    w = [inverse[i, h] for i in range(h + 1)]
    require(all(u > arb("0.00001") for u in w), "positive simplex")
    last = arb_mat(1, h + 1, [inverse[h, k] for k in range(h + 1)])
    for j in range(basis[-1]):
        # At a selected earlier column the value is zero by the inverse identity.
        if j not in basis:
            test = (last * arb_mat(h + 1, 1, column(j)))[0, 0]
            require(test < 0, ("separation", n, q, j))
    return w


def shifts(n, result):
    """Enclose a_i and a continuous proxy for the exact logarithmic coefficient."""
    t, w = result["t"], result["w"]
    P, E = polynomial(n, t, result["dual"])
    alpha = []
    low, high = arb(0), arb(0)
    for ti, wi in zip(t[:-1], w[:-1]):
        if ti.is_zero():
            continue
        z = ti**2
        Q = P(arb_poly([z, 1]))
        err = ((1 + 2 * z) * E).abs_upper()
        ai = wi * (Q[1] + 4 * z * Q[2] + arb(0, err)) / w[-1]
        require(ai > 0, "interior curvature")
        alpha.append(ai)
        high += ai / 6
        # If the ratio is rational, its reduced denominator exceeds D
        # provided that none of the first D multiples is an integer.
        ratio = ti / t[-1]
        D = 10**14
        separation = rational_gap(ratio, D)
        require(separation > 0, ("no denominator bound", n, ti))
        low += (ai / 6) * (1 - arb(1) / (D + 1) ** 2)
    return alpha, low, high


def rational_gap(x, D):
    """Exclude any fraction with denominator <= D by two Farey neighbors.

    Candidate endpoints come from the midpoint's exact dyadic fraction.
    The only acceptance conditions are the determinant, denominator
    inequalities and strict ball comparisons with the two rationals.
    """
    from fractions import Fraction

    mant, exp = x.mid().man_exp()
    y = Fraction(int(mant)) * Fraction(2) ** int(exp)
    a, b, c, d = 0, 1, 1, 1
    while b + d <= D:
        # y is in (a/b,c/d). Take as many mediant steps as possible.
        left = b * y.numerator - a * y.denominator
        right = c * y.denominator - d * y.numerator
        require(min(left, right) > 0 and left != right, "midpoint rational too simple")
        if left > right:
            j = min((D - b) // d, left // right)
            a, b = a + j * c, b + j * d
        else:
            j = min((D - d) // b, right // left)
            c, d = c + j * a, d + j * b
    require(b * c - a * d == 1 and 1 <= b <= D and 1 <= d <= D and b + d > D, "Farey")
    return arb.min(b * x - a, c - d * x)


def coefficients(raw):
    out = {}
    for n, x in raw.items():
        result = certify(n, "first", [], x)
        charges, low, high = shifts(n, result)
        out[n] = (result["t"], charges, low, high)
    return out


def main():
    table = coefficients(load_centres())
    with (DATA / "overshoot.csv").open(encoding="ascii") as stream:
        ref = list(csv.DictReader(stream))
    require([int(row["n"]) for row in ref] == list(table), "coefficient list")
    total = 0
    for row in ref:
        n = int(row["n"])
        _, a, low, high = table[n]
        total += len(a)
        ref_value = arb(row["log_coefficient"])
        if n <= 5:
            require(
                not a and low.is_zero() and high.is_zero() and ref_value.is_zero(),
                "zero case",
            )
        else:
            bound = low * arb(10) ** -18
            require(
                low > 0
                and abs(ref_value - low) < bound
                and abs(ref_value - high) < bound,
                "log coefficient",
            )
            require(0 < high - low < high * arb(10) ** -27, "denominator correction")
    print(
        len(table),
        "orders,",
        total,
        "strict interior contacts, denominator exclusion through 10^14.",
    )
    seen, calls, extra = set(), 0, 0
    for line in (DATA / "mesh.txt").read_text("ascii").splitlines():
        n, q, b, c, naive, *basis = map(int, line.split())
        key = (n, q, b, c)
        require(key not in seen, "repeated input")
        seen.add(key)
        w = prefix(n, q, b, c, naive, basis, table[n][0])
        calls += basis[-1]
        extra += basis[-1] - naive
        print(n, q, b, c, naive, basis[-1], min(w).str(10))
        if key in {(7, 21, 0, 0), (13, 8, 0, 0)}:
            times, charges = table[n][:2]
            args = [q * t for t in times[:-1] if not t.is_zero()]
            phases = [x - x.floor() for x in args]
            term = sum(a * x * (1 - x) for a, x in zip(charges, phases))
            estimate = q * times[-1] + term / q
            require(naive < estimate < naive + 1, "quadratic comparison")
            print("Ignoring the higher order term gives", estimate.str(14))
        if key == (7, 21, 0, 0):
            print("Weights at", *basis, ":", *(v.str(22) for v in w))
    require(len(seen) == 18 and calls == 4158, "mesh list")
    print(
        len(seen),
        "grid deadlines,",
        calls,
        "earlier ticks,",
        extra,
        "extra-tick examples.",
    )


if __name__ == "__main__":
    main()
