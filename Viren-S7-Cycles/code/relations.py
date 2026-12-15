"""Upper bounds on the numbers of oriented, conformally minimal relations.

This file counts multisets, allowing some reducible ones. The largest
ordinary alphabet used in the enumeration is the set of signed 15th roots.
See the paper for the descent that proves exhaustiveness.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache

DEGREES = range(3, 11)
# Rows indexed by the weight 3,...,10.
CENTRAL = (4, 8, 20, 50, 190, 736, 2226, 8086)
MOVING = (Fraction(2, 3), 0, Fraction(2, 5), 2, Fraction(30, 7), 8, 18, 51)


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


@lru_cache(None)
def root(m, i):
    """Encode coordinates in an integral tensor basis in base 128.

    Sums of at most 20 signed roots have coordinate magnitude at most 20.
    For any equality test a nonzero difference cannot be a base-128 carry.
    The CRT ordering is a choice of primitive root, irrelevant to the counts.
    """
    v = [1]
    for p in (3, 5):
        if m % p == 0:
            w = [int(i % p == r) - int(i % p == p - 1) for r in range(p - 1)]
            v = [x * y for x in v for y in w]
    check(m in (1, 3, 15), m)
    return sum(x * 128**r for r, x in enumerate(v))


def alphabet(m, kind):
    # kind = 0: ordinary, 1: conjugate-symmetric, -1: antisymmetric.
    if kind == 0:
        return [root(m, i) for i in range(m)]
    return [root(m, i) + kind * root(m, -i) for i in range(int(kind < 0), 1 + m // 2)]


def tables(m, kind, limit, targets=None):
    """For each sum, count nonempty reduced multisets by total weight.

    At a label choose either sign and a positive multiplicity, or skip it.
    No cancellation of opposite copies is allowed at the same label.
    """
    labels = alphabet(m, kind)
    out = defaultdict(Counter)

    def grow(first, size, s):
        if size and (targets is None or s in targets):
            out[s][size] += 1
        for j in range(first, len(labels)) if size < limit else ():
            for k in range(1, limit - size + 1):
                grow(j + 1, size + k, s + k * labels[j])
                grow(j + 1, size + k, s - k * labels[j])

    grow(0, 0, 0)
    return out


def times(a, b):
    c = Counter()
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= 10:
                c[i + j] += x * y
    return c


def rows(a, b, h):
    for _ in range(h):
        a = times(a, b)
    return a


def central_small(p, m, kind):
    h = (p - 1) // 2
    low = 2 if kind < 0 else 1
    anchor = tables(m, kind, 10 - low * h)
    satellites = tables(m, 0, 9 - low * (h - 1), anchor)
    result = Counter()
    for s in anchor.keys() & satellites.keys():
        if s:
            result.update(rows(anchor[s], satellites[s], h))
    return result


def unit_rows():
    # A symmetric sum of weight <=5 representing 1 uses only 3,5,7.
    # With no genuine 7-slice, use 15. Otherwise separate the 7-slices:
    # the centered part sums to s and every other slice must sum to s-1.
    a = tables(15, 1, 5, {1})[1]
    anchors = tables(15, 1, 2)
    anchors[0][0] = 1
    sides = tables(15, 0, 3)
    for s, c in anchors.items():
        if s != 1 and s - 1 in sides:
            r = rows(c, sides[s - 1], 3)
            a.update({k: v for k, v in r.items() if k <= 5})
    b = tables(15, 0, 5, {1})[1]
    return a, b


def report():
    center = Counter()
    moving = Counter()
    for p, m in ((3, 1), (5, 3), (7, 15)):
        ordinary = rows({0: 1}, tables(m, 0, 11 - p, {1})[1], p)
        print("moving patterns", p, tuple(ordinary[k] for k in DEGREES))
        for k, v in ordinary.items():
            moving[k] += Fraction(2 * v, p)
        for kind in (1, -1):
            c = central_small(p, m, kind)
            print("fixed", p, kind, tuple(c[k] for k in DEGREES))
            center.update(c)
    a, b = unit_rows()
    print("unit rows", tuple(a[i] for i in range(1, 6)), tuple(b[i] for i in range(1, 6)))
    for p in (11, 13, 17, 19):
        c = rows({i: 2 * v for i, v in a.items()}, b, (p - 1) // 2)
        print("fixed", p, 1, tuple(c[k] for k in DEGREES))
        center.update(c)
    check(tuple(center[k] for k in DEGREES) == CENTRAL, center)
    check(all(moving[k] <= MOVING[k - 3] for k in DEGREES), moving)
    print("fixed total", CENTRAL)
    print("moving coefficients", *[str(moving[k]) for k in DEGREES])
    # The two special symmetric centered triples up to sign. The first
    # is itself a translated triangle; only the second is exceptional.
    for m, ids in [(3, ((0, 1), (1, 1), (1, 1))), (15, ((3, 1), (5, -1), (6, 1)))]:
        check(sum(sign * (root(m, i) + root(m, -i)) for i, sign in ids) == 0, ids)
    print("Short-relation bounds verified.")


if __name__ == "__main__":
    report()
