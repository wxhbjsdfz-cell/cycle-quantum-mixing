"""Certified clipped-slit estimate for odd cycles.

Composite four-node Gauss quadrature. A complex Taylor bound on EACH
panel covers the quadrature error. All nodes, weights, matrix entries,
and the positive dual solve are enclosed by Arb. See the time paper.
"""

from flint import arb, arb_mat, ctx, fmpq


def require(p, msg):
    if not p:
        raise ArithmeticError(msg)


def Q(i, j=1):
    return arb(fmpq(i, j))


def pm(x):
    # An interval centered at zero of radius at least x.
    return arb(0, x.upper())


def nodes():
    for s in (-1, 1):
        z = ((3 + s * 2 * Q(6, 5).sqrt()) / 7).sqrt()
        weight = (18 - s * Q(30).sqrt()) / 36
        yield -z, weight
        yield z, weight


def panels(total, count):
    half = total / (2 * count)
    data = [(half * (1 + x), half * w) for x, w in nodes()]
    for j in range(count):
        y = (2 * j) * half
        for dx, w in data:
            yield y + dx, w


def mean_error_bound(length, count, radius, bound):
    # Uniform error per unit length for a polynomial of degree seven.
    q = length / (2 * count * radius)
    require(q < 1, "Taylor radius")
    return 2 * bound * q**8 / (1 - q)


def green(H, K):
    half = arb.pi() / 2
    count = 2048
    err = mean_error_bound(half, count, Q(1, 64), 12)
    grid = []
    for x, w in panels(half, count):
        y = x.sin()
        u = y.sin() ** 2
        grid.append((u, (K * K - u).sqrt(), y.sinc(), w / half))
    out = []
    for i, h in enumerate(H):
        v = h.sinh() ** 2
        c = (K * K + v).sqrt()
        if i == 0:
            a = Q(2).log() + sum(w * ((c + r) / s).log() for u, r, s, w in grid)
        else:
            a = sum(w * ((c + r).log() - (v + u).log() / 2) for u, r, s, w in grid)
        out.append(a + pm(err))
    return out


def matrices(H, K, step):
    # Each integration block of length step has ten panels. The survival
    # probabilities are averaged over consecutive blocks for interpolation.
    stop = 30
    count = 200 * stop
    block = 10
    bsize = 4 * block
    require(step.contains(Q(1, 20)), "block width")
    err = mean_error_bound(Q(stop), count, Q(1, 16), 4)
    pi = arb.pi()
    grid = [((u.cosh() ** 2 - K * K).rsqrt(), w * 2 / pi) for u, w in panels(Q(stop), count)]
    rem = 8 * Q(-stop).exp() * H[-1].exp()
    rows = []
    for i, h in enumerate(H):
        c = (K * K + h.sinh() ** 2).sqrt()
        values = [w * (x * c).atan() for x, w in grid]
        excess = sum(values) - h + pm(stop * err + rem)
        means = [
            sum(values[j * bsize : (j + 1) * bsize]) / step + pm(err) for j in range(len(H) - 1)
        ]
        p = [x - y for x, y in zip(means, means[1:] + [arb(0)])]
        rows.append([excess] + [int(i == j + 1) - v for j, v in enumerate(p)])
    return arb_mat(rows)


def certificate():
    K = Q(1823, 2000)
    step = Q(1, 20)
    H = [i * step for i in range(51)]
    L = green(H, K)
    M = matrices(H, K, step)
    dual = M.transpose().solve(arb_mat(len(H), 1, [1] + [0] * (len(H) - 1)))
    require(all(x > 0 for x in dual.entries()), "dual signs")
    result = (dual.transpose() * arb_mat(len(H), 1, L))[0, 0]
    return result, dual, H


def finite(n, dual, H):
    """Evaluate the same inequality for exact mixing at finite odd length n."""
    require(n >= 3 and n % 2 == 1, "expected an odd n >= 3")
    K = Q(1823, 2000)
    a = [arb.sin_pi_fmpq(fmpq(j, n)).sin() ** 2 for j in range(1, (n + 1) // 2)]
    L = []
    for h in H:
        v = h.sinh() ** 2
        c = (K * K + v).sqrt()
        L.append(2 * sum(((c + (K * K - u).sqrt()) / (v + u).sqrt()).log() for u in a) / n)
    return sum(x * y for x, y in zip(L, dual.entries()))


def main():
    import sys

    ctx.prec = 144
    result, w, H = certificate()
    print("positive multipliers", len(H))
    print("smallest multiplier", min(x.lower() for x in w.entries()).str(9))
    print("odd lower certificate", result.str(15))
    require(Q(1249653, 1000000) < result < Q(1249654, 1000000), "lower comparison")
    require(all(x > Q(5, 1000) for x in w.entries()), "multiplier margin")
    print("Clipped-slit estimate verified.")
    for arg in sys.argv[1:]:
        n = int(arg)
        print(n, "lower bound for 4T/n", finite(n, w, H).str(14))


if __name__ == "__main__":
    main()
