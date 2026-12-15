"""Check all coefficient estimates for the degree-eight nonnegative test."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial

# (100 - 60 T + 7 T^2)^2
NUM = (10000, -12000, 5000, -840, 49)
DEN = 4136
C2 = Q(302, 517)


def parts(weight, high=8):
    if weight == 0:
        yield ()
    for i in range(1, min(weight, high) + 1):
        for t in parts(weight - i, i):
            yield (i,) + t


@lru_cache(None)
def multinomial(q, pattern, k):
    """Coefficient of z^v in (sum(z_i + 1/z_i))^(2k), divided by (2k)!.

    All missing coordinates have target exponent 0. Order and signs of
    the specified exponents do not affect this coefficient.
    """
    n = 2 * k - sum(pattern)
    if n < 0 or n % 2:
        return Q(0)
    t = n // 2
    a = [Q(1)] + [Q(0)] * t
    for h in pattern + (0,) * (q - len(pattern)):
        b = [Q(1, factorial(i) * factorial(i + h)) for i in range(t + 1)]
        a = [sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(t + 1)]
    return a[t]


def numerator(L, sector, x, y):
    """Return the coefficient multiplied by L^4. This is polynomial in L."""
    tot = Q(0)
    for k, c in enumerate(NUM):
        if sector == -1:
            # Only balanced exponents occur. Separate the two multinomials.
            term = factorial(k) ** 2 * multinomial(L, x, k)
        else:
            a = (L + sector) // 2
            b = L - a
            term = (
                sum(
                    comb(k, j)
                    * factorial(2 * j)
                    * factorial(2 * (k - j))
                    * multinomial(a, x, j)
                    * multinomial(b, y, k - j)
                    for j in range(k + 1)
                )
                / 2**k
            )
        tot += c * term * L ** (4 - k)
    return tot / DEN


def interpolate(sector, x, y):
    # Five integer values determine a polynomial of degree at most four.
    # A sixth one, on the same parity class, is checked independently.
    X = [24 + 2 * j + max(0, sector) for j in range(6)]
    p = [Q(0)] * 5
    for i in X[:5]:
        f = [numerator(i, sector, x, y)]
        for j in X[:5]:
            if i == j:
                continue
            g = [Q(0)] * (len(f) + 1)
            for t, a in enumerate(f):
                g[t] -= j * a / (i - j)
                g[t + 1] += a / (i - j)
            f = g
        p = [a + b for a, b in zip(p, f)]
    if sum(p[i] * X[5] ** i for i in range(5)) != numerator(X[5], sector, x, y):
        raise ArithmeticError("interpolation")
    return list(reversed(p))


def check():
    for sector in (-1, 0, 1):
        largest = [Q(0)] * 5
        count = 0
        for k in range(5):
            for i in range(k + 1) if sector >= 0 else [k]:
                for x, y in product(parts(2 * i), parts(2 * (k - i))):
                    count += 1
                    p = interpolate(sector, x, y)
                    if any(p[:k]):
                        raise ArithmeticError((x, y, p))
                    if k == 0:
                        if (
                            p[0] != 1
                            or p[1] + sum(abs(p[j]) / 1024 ** (j - 1) for j in range(2, 5)) >= 0
                        ):
                            raise ArithmeticError(p)
                        largest[0] = p[0]
                    elif k == 1:
                        if p[1] != -C2 / (2 if 2 in x + y else 1):
                            raise ArithmeticError(p)
                        # In the balanced case the shape (2) is absent.
                        largest[1] = max(
                            largest[1], sum(abs(p[j]) / 1024 ** (j - 2) for j in range(2, 5))
                        )
                    else:
                        largest[k] = max(
                            largest[k], sum(abs(p[j]) / 1024 ** (j - k) for j in range(k, 5))
                        )
        caps = (
            ["1", "0.83", "0.95", "0.55", "7"] if sector < 0 else ["1", "1.72", "1.42", "1.5", "30"]
        )
        if not all(v <= Q(c) for v, c in zip(largest, caps)):
            raise ArithmeticError(largest)
        if C2 + largest[1] / 1024 > Q("0.59") or C2 / 2 > Q("0.293"):
            raise ArithmeticError("second order")
        print("sector", sector, "shapes", count, "bounds", *[str(x) for x in largest])
    print("Test polynomial bounds verified.")


if __name__ == "__main__":
    check()
