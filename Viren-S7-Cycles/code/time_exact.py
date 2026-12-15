"""Exact arithmetic for the two cutoffs on C6 and the odd-cycle constant."""

from fractions import Fraction as Q
from math import comb

import sympy as s


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def odd_bound():
    B = Q(8, 7)
    y = (4 * B - 1) / (4 * B + 1)
    log_lower = 2 * sum(y ** (2 * j + 1) / (2 * j + 1) for j in range(80))
    sub = sum(Q(comb(2 * j, j) ** 2, 2 * j * 16**j) / B ** (2 * j) for j in range(1, 81))
    tail = B ** (-162) / (162 * (1 - B ** (-2)))
    lower = (log_lower - sub - tail) / B
    check(lower > Q("1.21564"), "odd bound")
    print("Certified lower bound 1.21564. Rational test rounded to", float(lower))
    for n in range(3, 52, 2):
        u = s.symbols("u")
        # sin(n arcsin u)/(n u), including its limiting value at zero
        P = (
            sum(
                (-1) ** j
                * comb(n, 2 * j + 1)
                * u ** (2 * j)
                * (1 - u * u) ** ((n - 2 * j - 1) // 2)
                for j in range((n + 1) // 2)
            )
            / n
        )
        check(s.Poly(P, u).LC() == (-1) ** (n // 2) * s.Rational(2 ** (n - 1), n), n)
        check(P.subs(u, 0) == 1, n)


def hexagon():
    x, c, u = s.symbols("x c u")
    F = 25 * c**3 + 34 * c**2 + 7 * c - 3
    z = (25 * c**2 - 16 * c - 24) / 18
    lo, hi = s.Rational(-902264, 10**6), s.Rational(-902263, 10**6)
    check(F.subs(c, lo) < 0 < F.subs(c, hi), "signs")
    check(75 * hi**2 + 68 * lo + 7 > 6, "slope")
    q1 = 2 * x**2 + 2 * x - 1
    q2 = 8 * x**3 - 6 * x + 1
    q3 = 8 * x**4 - 4 * x**2 - 1
    law = [
        -(575 * c**2 + 307 * c - 246) / 1134,
        -2 * (16175 * c**2 + 11798 * c - 3061) / 2313,
        (4223875 * c**2 + 3051995 * c - 543156) / 291438,
    ]
    check(s.expand(sum(law)) == 1, "total mass")
    for y, l in zip(law + [z], [48, 465, 486, 599]):
        f = s.Poly(y, c)
        v = [f.nth(0) + f.nth(1) * a + f.nth(2) * b * b for a in (lo, hi) for b in (lo, hi)]
        check(l < 1000 * min(v) and 1000 * max(v) < l + 1, (y, v))
    for q in (q1, q2, q3):
        val = sum(m * q.subs(x, v) for m, v in zip(law, [1, z, c]))
        check(s.rem(val, F, c) == 0, q)
    mat = s.Matrix([[q.subs(x, v) for v in (1, z, c)] for q in (s.Integer(1), q1, q2)])
    check(s.rem(mat.det() + 3 * (674 * c**2 + 802 * c + 267) / 25, F, c) == 0, "det")
    check(802**2 - 4 * 674 * 267 < 0, "nonzero")
    A = -625 * c**4 / 648 - 25 * c**3 / 162 + 155 * c**2 / 162 + 29 * c / 54 + s.Rational(7, 36)
    B = 25 * c**2 / 72 - 7 * c / 72 - s.Rational(5, 24)
    test = (1 - x) * (x - c) * (x - z) ** 2
    diff = F * (50 * c**2 * x - 50 * c**2 - 32 * c * x + 107 * c - 30 * x - 60) / 648
    check(s.expand(test - A * q1 - B * q2 + q3 / 8 - diff) == 0, "dual identity")
    m = [1, u, s.Rational(1, 2) - u, (3 * u - s.Rational(1, 2)) / 4, s.Rational(3, 8) - u / 2]
    H = s.Matrix(3, 3, lambda i, j: m[i + j])
    K = s.Matrix(2, 2, lambda i, j: m[i + j] - m[i + j + 2])
    check(s.expand(H.det() + 3 * (20 * u**2 - 4 * u - 1) / 64) == 0, "H")
    check(s.expand(K.det() + 3 * (2 * u + 1) * (6 * u - 1) / 64) == 0, "K")
    U = (1 - s.sqrt(6)) / 10
    t1 = (2 - s.sqrt(6) - s.sqrt(10)) / 4
    t2 = (2 - s.sqrt(6) + s.sqrt(10)) / 4
    check(-1 < t1 < lo < hi < U < t2 < 1, "ordering")
    p = (t2 - U) / (t2 - t1)
    check(
        all(
            s.expand(p * t1**j + (1 - p) * t2**j - y) == 0
            for j, y in enumerate([s.sympify(a).subs(u, U) for a in m])
        ),
        "two-point moments",
    )
    check(
        s.simplify(H.subs(u, U) * s.Matrix([-s.sqrt(6) / 4, s.sqrt(6) / 2 - 1, 1]))
        == s.zeros(3, 1),
        "kernel",
    )
    c0 = s.CRootOf(F, 0)
    check(lo < c0 < hi, "root")
    print("Exact hexagon identities verified. Numbers below are rounded.")
    for time, mass in [
        (s.Integer(0), law[0]),
        (s.acos(z), law[1]),
        (s.acos(c), law[2]),
        (s.acos(t2), 1 - p),
        (s.acos(t1), p),
    ]:
        print(time.subs(c, c0).evalf(17), mass.subs(c, c0).evalf(17))


if __name__ == "__main__":
    odd_bound()
    hexagon()
