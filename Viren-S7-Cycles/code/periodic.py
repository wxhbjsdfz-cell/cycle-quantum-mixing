"""Enclosed periodic potential certificate. Verify the upper bound in Paper III.

The search is not an input to this program. The complete integer table
is included below. Quadrature errors and interpolation losses precede
all comparisons. Conversion to float is restricted to display output."""

from math import comb

from flint import acb, arb, arb_series, ctx, fmpq

ctx.prec = 208


def Q(i, j=1):
    return arb(fmpq(i, j))


def pm(x):
    return arb(0, x.upper())


def require(p, msg):
    if not p:
        raise ArithmeticError(msg)


A = Q(1249799, 1000000)
R = 3 * A
B = Q(11465, 10000)
K, D = (B / 3).sin_cos()
C = [
    Q(i, 10**12)
    for i in [
        0,
        38096780406,
        32979774037,
        20173689912,
        -15274462904,
        -63988159845,
        71707723917,
        -14582797093,
        -7457671338,
        -15932084401,
        8492421260,
        43290731867,
        -53324283541,
        5869817723,
        9648475577,
        16177510638,
        -3855437283,
        -30707327196,
        15908568578,
        11479709545,
        1121135509,
        -10977724195,
        -4459962370,
        8380363378,
        0,
        0,
        -1577345072,
        0,
        -44117278,
        0,
        0,
        927450362,
        -694071263,
        0,
        61749285,
        0,
        -46066806,
        0,
        0,
        93038052,
        -59877185,
    ]
]
PI = arb.pi()


def evaluate(z):
    s = Q(0)
    for c in reversed(C[1:]):
        s = z * (s + c)
    return s


def ang(N):
    for j in range(N):
        s = ((2 * j + 1) * PI / (4 * N)).sin()
        c = (s / 3).cos()
        v = (c * c - D * D).sqrt()
        yield s, c, v, v / c


def trigonometric(a, N):
    require(len(a) <= N, "alias size")
    return acb.dft(list(a) + [0] * (N - len(a)))


def real_axis():
    N = 1280
    J = 112
    v0 = K.atanh()
    h = Q(1, 5)
    v1 = ((h / 3).cosh() / D).acosh()
    d1 = v1.tanh()
    m1 = m3 = aa = bb = Q(0)
    p = [Q(0)] * (J + 1)
    for s, c, v, y in ang(N):
        m1 += 1 / y
        m3 += (y**-2 - 1) / y
        aa += ((K + y) * 6 * c / (D * (s / 3).sinc())).log()
        bb += (y / d1).atanh()
        r = (1 - y) / (1 + y)
        t = Q(1)
        for i in range(1, J + 1):
            t *= r
            p[i] += t
    err = pm(2 * Q(10**5) / (Q(4 * N, 64).exp() - 1))
    m1 = m1 / N + err
    m3 = m3 / N + err
    H0 = R * v0 + evaluate((-2 * v0).exp()) - aa / N + err
    H1 = R * v1 + evaluate((-2 * v1).exp()) - bb / N + err
    z = 2 * (H1 - H0 - h.asinh()) / h**2
    print("H0", H0, "curvature bracket", z, z * (1 + h * h / B**2), flush=True)
    require(z > Q(1, 2) and z * (1 + h * h / B**2) < Q(7, 10), "curvature")

    def boundary(a, N, loss, msg):
        samples = trigonometric(a, N)
        err = (2 * PI / N) ** 2 * sum(j * j * abs(c) for j, c in enumerate(a)) / 8 + loss
        low = min(x.real.lower() for x in samples[: N // 2 + 1]) - err
        print(msg, low, flush=True)
        return low

    # Fourier series of the normal derivative on the extra arc.
    a = [R - 1] + [-2 * (v / N + err) for v in p[1:]]
    for i, c in enumerate(C):
        a[i] -= 2 * i * c
    r = Q(7, 10)
    require(
        (1 - (1 - (D / (Q(1, 3).cos())) ** 2).sqrt())
        / (1 + (1 - (D / (Q(1, 3).cos())) ** 2).sqrt())
        < r,
        "tail ratio",
    )
    require(boundary(a, 65536, 2 * r ** (J + 1) / (1 - r), "density") > 0, "density sign")
    require(boundary([H0] + [-c for c in C[1:]], 32768, 0, "free") > Q(6, 10**6), "free arc")
    endpoint = Q(1, 5)
    require((Q(1, 3).cos() / D).acosh() < endpoint, "endpoint")
    n = 8192
    sec = 2 * m3 * endpoint + 4 * sum(i * i * abs(c) for i, c in enumerate(C))
    step = endpoint / n

    def value(k):
        return H0 - ((R - m1) * k - m3 * k**3 / 3 + evaluate((-2 * k).exp()))

    gap = min(value(i * step).lower() for i in range(n + 1)) - sec * step**2 / 8
    print("gap", gap, flush=True)
    require(gap > Q(6, 10**6), "gap sign")


def coeffs():
    M = 5400
    N = 1664
    a = [Q(0)] * (M + 1)
    for s, c, v, y in ang(N):
        w = acb(0, 2 * s / 3).exp()
        # U_{m-1}(cos t) = sin(m t)/sin t with t = 2s/3
        # Consecutive complex powers with periodic reseeding
        t = 4 * c * v / (2 * s / 3).sin()
        pw = w
        for j in range(1, M + 1):
            if j % 64 == 0:
                pw = acb(0, 2 * s * j / 3).exp()
            a[j] += pw.imag * t
            pw *= w
    err = pm(8 * M * (M * Q(1, 16).sinh() * 2 / 3).exp() / ((4 * N * Q(1, 16)).exp() - 1))
    ctx.cap = M + 1
    z = arb_series([0, 1])
    W = (1 - 2 * (2 * B / 3).cos() * z + z * z).sqrt()
    u = (1 + z - W) / (1 + z + W)
    pol = arb_series([0])
    for i in reversed(range(1, len(C))):
        pol = u * (pol + 2 * i * C[i])
    F = (1 - z) / W * (arb_series([R] + [x / N + err for x in a[1:]]) - pol)
    aa = [Q(0)] + [-F[i] / (2 * i) for i in range(1, M + 1)]
    print("Fourier", aa[1], aa[2], aa[3], aa[-1], flush=True)
    require(
        all((abs(t) <= R / i and t.rad() < Q(1, 10**18)) for i, t in enumerate(aa[1:], 1)),
        "series check",
    )
    return aa


def halfplane(a):
    M = len(a) - 1
    u0 = (-Q(2, 375)).exp()  # exp(-2 b / d) for b = 1/125
    delta = PI / 8
    k = 18
    W = [[Q(comb(i, j), comb(k, j)) for j in range(i + 1)] for i in range(k + 1)]
    sins = [(m * delta).sin() for m in range(M + 1)]
    stats = [0, 0, 0]

    def bound(l, u, depth, edge):
        m = 1
        while u**m > Q(1, 10**12) and m < M:
            m += 1
        d = u - l
        eta = d / (1 - l)
        err = 2 * R * (u**m + eta ** (k + 1)) / (1 - u)
        c = sum(abs(a[i]) * i**4 * u ** (i - 1) for i in range(1, m + 1))
        N = 64
        while N <= m or (2 * PI / N) ** 4 * c / 64 > Q(4, 10**8):
            N *= 2
        errx = err + (2 * PI / N) ** 4 * c / 64
        # Power coefficients in the scaled coordinate on [l,u],
        # then conversion to Bernstein coefficients on [0,1].
        g = [Q(1)]
        tbl = [[Q(0)] for i in range(k + 1)]
        for j in range(1, m + 1):
            if j > 1:
                g = (
                    [l * g[0]]
                    + [l * g[b] + d * g[b - 1] for b in range(1, len(g))]
                    + ([d * g[-1]] if len(g) <= k else [])
                )
            for i, row in enumerate(tbl):
                row.append(a[j] * sum(x * y for x, y in zip(g, W[i])))

        def trig(t, N):
            stats[1] += 2
            stats[2] += 2 * N
            # Bound the local second derivative using a fourth derivative bound.
            vals = trigonometric(t, N)
            ders = trigonometric([-j * j * z for j, z in enumerate(t)], N)
            step = (2 * PI / N) ** 2 / 8
            vx = vals[0].real
            j0 = N // 16
            top = vals[j0].real.upper()
            for j in range(j0, N // 2):
                high = vals[j].real.max(vals[j + 1].real).upper()
                bound = abs(ders[j].real).max(abs(ders[j + 1].real)).upper()
                top = top.max((high + step * bound).upper())
            return vx - top - errx

        mark = Q(10)
        markd = Q(10)
        for i, t in enumerate(tbl):
            der = sum(z * j * sins[j] for j, z in enumerate(t)) - err
            low = trig(t, N)
            need = Q(6, 10**6) if edge and i == k else Q(0)
            if der > 0 and not low > need:
                for mul in (2, 4, 8):
                    low = trig(t, mul * N)
                    if low > need:
                        break
            if not (der > 0 and low > need):
                print("split", float(l), float(u), i, float(der), float(low), N, flush=True)
                require(depth < 9 and (not edge or i < k), "inconclusive")
                mid = (u + l) / 2
                bound(l, mid, depth + 1, False)
                bound(mid, u, depth + 1, edge)
                return
            mark = mark.min(low)
            markd = markd.min(der)
            if edge and i == k:
                require(low > Q(96, 10**7), "top bound")
                print("top", low, flush=True)
        stats[0] += 1
        print(
            "pass",
            round(float(l), 6),
            round(float(u), 6),
            m,
            N,
            "F",
            round(float(mark), 10),
            "dx",
            round(float(markd), 10),
            flush=True,
        )

    u = u0
    edge = True
    while not u.is_zero():
        require(u > 0, "positive endpoint")
        l = 1 - (1 - u) * Q(5, 4)
        if l < 0:
            l = Q(0)
        else:
            require(l > 0, "branch ambiguous")
        bound(l, u, 0, edge)
        edge = False
        u = l
    print("panels", stats[0], "DFTs", stats[1], "total length", stats[2])


def verify():
    real_axis()
    a = coeffs()
    halfplane(a)
    v = Q(116, 100)
    w = v / (v * v - 1).sqrt()
    require(w.acosh() - v * w.log() < Q(514, 1000), "inverse cost")
    require(v * (1 - Q(2).log()) < Q(514, 1000), "core cost")
    require(2 * (2 / v).acosh() - (4 - v * v).sqrt() > Q(64, 100), "inverse windings")
    require(2 * Q(5, 4).asinh() - Q(1251, 1000) * Q(5, 4) > Q(53, 100), "saddle margin")
    print("Periodic potential and correction bounds verified.")


if __name__ == "__main__":
    verify()
