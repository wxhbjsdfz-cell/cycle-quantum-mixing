"""Proof checks for the compact radial kernel and the odd upper bound.

SymPy checks rational identities and root counts. All strict transcendental
inequalities use Arb enclosures. No printed decimal is used as input to a
subsequent calculation.
"""

import sympy as sy
from flint import arb, ctx, fmpq


def check(test, what):
    if not test:
        raise ArithmeticError(what)


def Q(n, d=1):
    return arb(fmpq(n, d))


def rational_identities():
    k, t = sy.symbols("k t", positive=True)
    c = t * (1 - k * k) / (1 - k * k * t * t)
    x = (1 / k + k) / 2
    y = (1 / (k * t) + k * t) / 2
    H = k * (1 - t * t) / (1 - k * k * t * t)
    V = 1 + 2 * k * t * t - 2 * k**3 * t * t - k**4 * t**4
    J = V / (t * (1 + k) ** 2 * (1 - k * k * t * t))
    check(sy.cancel(x - c * y - H) == 0, "difference")
    check(sy.cancel((c + y) / (1 + x) - J) == 0, "quotient")
    F = (1 - k * k * t * t) ** 2 - 2 * k * (1 + k) ** 2 * t * t
    d = H.diff(k) + J.diff(k) / J
    expected = (
        -(1 - k) * (1 - t * t) * (1 + k * k * t * t) * F / ((1 + k) * (1 - k * k * t * t) ** 2 * V)
    )
    check(sy.cancel(d - expected) == 0, "partial in k")
    U = (1 + k) * (1 + k**3 * t * t) / ((1 + k * k) * (1 - k * k * t * t))
    residue = sy.cancel(1 + t * U * (H.diff(t) + J.diff(t) / J))
    check(sy.rem(residue.as_numer_denom()[0], F, t) == 0, "partial in t")
    R = sy.Rational(849, 625)
    B = 2 * (1 + k * k) ** 2 * R**2 + 2 * (k**4 - 1) * R - 3 * k * (1 + k) ** 2
    check(sy.Poly(B, k).count_roots(0, 1) == 2, "stationary points")
    for a in [38114301, 68037778]:
        i, j = sy.Rational(a, 10**8), sy.Rational(a + 1, 10**8)
        check(B.subs(k, i) * B.subs(k, j) < 0, "isolating interval")
    print("Rational identities and two isolating intervals verified.")


def display(key, v):
    print(key, v.str(14))


def angle():
    R = Q(849, 625)
    t = Q(3).sqrt() - Q(2).sqrt()
    value = t.log() + R * (1 + ((1 + t * t) / (4 * t)).log())
    check(value > Q(16, 1000), "junction")
    check(1 - R * (1 - t * t) / (1 + t * t) < 0, "slope before junction")
    display("junction", value)
    for a, low in [(38114301, Q(5, 1000)), (68037778, Q(5, 100000))]:
        # k covers the closed interval [a,a+1]/10^8.
        k = arb(2 * a + 1, 1) / 200000000
        t = Q(2).sqrt() / (k.sqrt() * (1 + k + (1 + 4 * k + k * k).sqrt()))
        V = 1 + 2 * k * t * t - 2 * k**3 * t * t - k**4 * t**4
        J = V / (t * (1 + k) ** 2 * (1 - k * k * t * t))
        value = t.log() + R * (k * (1 - t * t) / (1 - k * k * t * t) + J.log())
        check(value > low, "stationary value")
        display("stationary value", value)


def constants():
    R = Q(849, 625)
    A = Q(1343, 1000)
    r = Q(49, 40)

    def h(b):
        return (1 + b * b).sqrt()

    def g(b):
        return b.asinh() + R * (h(b) - 1 + (2 / (1 + h(b))).log())

    def slope(b):
        return 1 / h(b) + R * b / (1 + h(b))

    check(R > 3 * Q(3).sqrt() / 4, "strict convexity")
    check(slope(Q(23)) > A, "saddle inside range")
    tail = 21 * A - g(Q(21))
    main_alias = 2 * Q(1).asinh() - g(Q(1))
    check(tail > Q(52315, 100000), "truncation")
    check(main_alias > Q(57, 100), "winding at base law")
    l, u = Q(549, 1000), Q(55, 100)
    check(slope(l) < r < slope(u), "core saddle interval")
    # Tangent to the convex function g at l, with r>g'(l).
    core = r * l - g(l) + (r - slope(l)) * (u - l)
    check(core < Q(491, 10000), "density floor")
    B = r / (r * r - 1).sqrt()
    growth = B.acosh() + r * ((2 / B).log() - 1)
    loss = r * (1 - Q(2).log())
    check(growth > 0 and growth + loss < Q(4734, 10000), "interpolation")
    winding = 2 * (2 / r).acosh() - (4 - r * r).sqrt()
    check(winding > Q(56, 100), "winding on correction disk")
    for name, v in [
        ("tail", tail),
        ("base alias", main_alias),
        ("core upper", core),
        ("interpolation", growth + loss),
        ("correction alias", winding),
    ]:
        display(name, v)
    # Exponents after absorbing all polynomial prefactors for sufficiently large n.
    check(Q(5231, 10000) - Q(4736, 10000) > Q(492, 10000), "positive margin")


def main():
    ctx.prec = 192
    rational_identities()
    angle()
    constants()
    print("Odd-cycle disk bounds verified at", ctx.prec, "bits.")


if __name__ == "__main__":
    main()
