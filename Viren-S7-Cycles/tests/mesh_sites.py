"""Second check of the unshifted, noiseless logarithmic coefficient.

Uses the first-root enclosures and curvature sum already certified in
Paper V. This program reuses its site coordinates. Independently of the
Farey algorithm, a common continued-fraction prefix rules out short ratios.
"""

import csv
from fractions import Fraction as Q

from flint import arb, arb_mat, ctx
from site_certificates import DATA, check, equations


def long_prefix(n1, n2):
    """Integer centers with cube radius 2^48 in the same units."""
    delta = 2**48
    x, y = Q(n1 - delta, n2 + delta), Q(n1 + delta, n2 - delta)
    check(0 < x < y < 1, "time ratio enclosure")
    prev, curr = 1, 0
    while curr <= 10**14:
        a = x.numerator // x.denominator
        check(a < x and y < a + 1, "common prefix")
        prev, curr = curr, a * curr + prev
        x, y = 1 / (y - a), 1 / (x - a)
    return curr


def read_table(name):
    with (DATA / (name + ".csv")).open(encoding="ascii") as stream:
        return {int(d["n"]): d for d in csv.DictReader(stream)}


def separate(n, numbers, costs, rounded):
    """C = (kappa-zeta-H''(T)/2)/6 up to the rational correction."""
    h = n // 2
    ctx.prec = 6 * n + 288
    r = (n + 1) // 4
    check(len(numbers) == h, "length")
    for v in numbers[: r - 1]:
        long_prefix(v, numbers[r - 1])
    if n < 7:
        check(r == 1 and rounded == "0", "zero case")
        return r - 1
    # The interval root and regularity are proved separately by the site replay.
    x = [arb(a) / 2 ** (4 * n + 144) for a in numbers]
    rad = arb(2) ** (-4 * n - 96)
    cosines, get = equations(n, "first", [])
    _, J, *_ = get(x)
    _, box, t, w, free, amplitudes = get([a + arb(0, rad) for a in x])
    check(free == r, "time count")
    pre = J.inv().mid()
    col = arb_mat(h, 1, [-w[-1] if i + 1 == r else 0 for i in range(h)])
    y = (pre.transpose() * (pre * box).transpose().solve(col)).entries()
    # Compute U'' directly from eigenvalues, independent of the neighbor
    # formula in the jitter check. All amplitude blocks represent n U.
    k = len(t)
    modes = []
    for j in range(h + 1):
        lam = 2 * cosines[j]
        s, c = (lam * t[-1]).sin_cos()
        a = -(lam**2) * (2 if j else 1)
        modes.append((a * c, a * s))
    total = arb(0)
    for j in range(1, h + 1):
        dd_re, dd_im = [
            sum(cosines[i * j % n] * v[l] for i, v in enumerate(modes)) for l in (0, 1)
        ]
        u, v, du, dv = [amplitudes[j][a * k - 1] for a in range(1, 5)]
        # This is half the second derivative of n p_j - 1.
        total += y[j - 1] * (du * du + dv * dv + u * dd_re + v * dd_im) / n

    # The jitter table has 10^-18 relative accuracy. Reconstruct the exact
    # aggregate from the true terminal curvature and independent interior
    # curvatures so that no rounded values are subtracted at close tolerance.
    pos = arb(0)
    zero, H = arb(0), arb(0)
    for l in range(k - 1):
        half = arb(0)
        for j in range(1, h + 1):

            def value(m):
                return amplitudes[min(m % n, (-m) % n)]

            for i in (l, l + k):
                center = value(j)[i]
                second = -(2 * center + value(j - 2)[i] + value(j + 2)[i])
                half += y[j - 1] * (value(j)[i + 2 * k] ** 2 + center * second) / n
        a = w[l] * half / w[-1]
        check(a > 0, "curvature")
        if t[l].is_zero():
            zero = a
        else:
            pos += a
    H = pos + zero + total
    check(abs(H - arb(costs["kappa"])) * 10**18 < H, "kappa")
    if zero.is_zero():
        check(costs["zeta"] == "0", "origin absent")
    else:
        check(abs(zero - arb(costs["zeta"])) * 10**18 < zero, "origin")
    proxy = (H - zero - total) / 6
    r = arb(rounded)
    check(abs(r - proxy) * 10**19 < proxy, "rounded proxy")
    # 10^-28 is an upper bound on the relative loss for rational ratios.
    check(
        abs(r - proxy) + proxy * arb(10) ** -28 < proxy * arb(10) ** -18 / 2,
        "total error",
    )
    return free - 1


def main():
    jitter, coeff = read_table("jitter"), read_table("overshoot")
    nums = {}
    for path in sorted(DATA.glob("odd-*.txt")):
        for line in path.read_text("ascii").splitlines():
            n, *x = map(int, line.split())
            check(n not in nums, "repeated input")
            nums[n] = x
    check(
        sorted(nums) == sorted(jitter) == sorted(coeff) == list(range(3, 258, 2)),
        "orders",
    )
    count = 0
    for n, x in nums.items():
        count += separate(n, x, jitter[n], coeff[n]["log_coefficient"])
    print(
        "Site and continued-fraction checks passed for",
        len(nums),
        "orders and",
        count,
        "interior ratios.",
    )


if __name__ == "__main__":
    main()
