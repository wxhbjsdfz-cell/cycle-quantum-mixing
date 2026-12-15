"""Evaluate the tail inequalities with exact rationals at their worst endpoints."""

from fractions import Fraction as Q
from math import comb

from relations import CENTRAL, MOVING


def inventory(L, tri):
    a = {d: u * L + c for d, (u, c) in enumerate(zip(MOVING, CENTRAL), 3)}
    if not tri:
        a[3] = a[4] = 0
        a[6] = 50
    # The ordinary generating function for multisets of the atoms.
    r = [Q(1)] + [Q(0)] * 10
    for d, count in a.items():
        t = r.copy()
        for i in range(11 - d):
            prod = Q(1)
            for j in range(1, (10 - i) // d + 1):
                prod *= Q(count + j - 1, j)
                t[i + d * j] += r[i] * prod
        r = t
    return a, r


def endpoint(s, split, tri):
    """s is sqrt(L), split means 4 divides n, tri means 3 divides n."""
    L = s * s
    a, r = inventory(L, tri)
    b = Q("1.01") / s
    rt2 = Q("1.415")
    rt6 = Q("2.45")
    # p D^2 <= E f^2; E f^3 <= k D^3.
    p = 1 - 6 * r[4] * b**2 - (6 * b if split and tri else 0)
    k = 2 * rt2 + 90 * a[6] * b**3
    if tri:
        k += 96 * b + 3 * rt2 * (1 + rt6 * b) ** 2 + 32 * b
    if split:
        k += (6 * r[3] + 36 * r[4] + 90 * r[5]) * b**3
        if tri:
            k += 60 * b
    # Bounds on the coefficient of the test at any nonzero even length.
    caps = ["0.59", "1.42", "1.50", "30"] if split else ["0.59", "0.95", "0.55", "7"]
    B = {2 * i: Q(c) / L**i for i, c in enumerate(caps, 1)}
    B[10] = B[12] = 0
    # Constant and linear parts of the upper bound E(hP) <= u + v D.
    u = 1 - Q("0.584") * (2 - Q(2, L))
    v = rt2 * Q("1.72" if split else "0.83") / L
    if split:
        v += Q("0.293") * rt2 / s + Q("0.585") * 2 * b / s
    for d in range(3, 11):
        if d % 2:
            if split:
                v += 2 * s * b * r[d] * B[d + 1]
                v += (4 * s * b if d == 3 and tri else d * b * r[d]) * B[d - 1]
        else:
            u += r[d] * B[d]
            v += rt2 * L * r[d] * B[d + 2]
            if d == 6 and tri:
                # Bound in the one-cancellation column.
                if not (2 * (a[3] + 1) + a[6] <= 4 * L and r[6] <= Q(1, 4) * L**2):
                    raise ArithmeticError("incidence")
                v += 5 * L**2 * B[6]
                v += (
                    2 * L + 15 * (a[6] + 2 * a[3] + 1) * b + (rt2 * s * (L + 4) / 3 if split else 0)
                ) * B[4]
            else:
                v += d * rt2 * s * r[d] * B[d]
                v += comb(d, 2) * b * r[d] * B[d - 2]
    return p, k, u, v


# (s, split, tri, lower bound on p, upper bounds on k,u,v and D)
CASES = [
    (128, True, True, "0.949", "11.00", "-0.167", "0.0105", 13),
    (48, False, True, "0.978", "15.0", "-0.167", "0.0050", 16),
    (32, True, False, "1", "4.3", "-0.166", "0.0180", 5),
    (32, False, False, "1", "4.3", "-0.166", "0.0180", 5),
]


def main():
    for s, split, tri, P, K, U, V, W in CASES:
        p, k, u, v = endpoint(s, split, tri)
        P, K, U, V = map(Q, (P, K, U, V))
        print(f"s={s} split={split} tri={tri}", *[f"{float(t):.9f}" for t in (p, k, u, v)])
        if not (p >= P and k <= K and u <= U and 0 <= v <= V):
            raise ArithmeticError((s, p, k, u, v))
        if not (0 < P <= 1 and P * P * W * W > K * W + 1 and U + V * W < 0):
            raise ArithmeticError((P, K, U, V, W))
    print("Tail inequalities verified.")


if __name__ == "__main__":
    main()
