"""A certified combination of disk mean inequalities for the odd-cycle limit."""

from itertools import pairwise

from flint import arb, arb_mat, ctx, fmpq

ctx.prec = 144


def require(p, msg):
    if not p:
        raise ArithmeticError(msg)


def Q(i, j=1):
    return arb(fmpq(i, j))


def pm(x):
    return arb(0, x.upper())


K = Q(9292, 10000)
a = [(2 * j + 1, Q(c, 10000)) for j, c in enumerate((-277, -716, -194, -223, -19, -76))]
N = 360
step = Q(1, 120)


def height(t, kind):
    if kind == 2:
        u = t.tanh().asin()
        return t + sum(c * (j * u).sin() for j, c in a), 1 + sum(
            j * c * (j * u).cos() for j, c in a
        ) / t.cosh()
    if kind == 1:
        x = (t / 2).tanh()
        v = [(j, c * (-1) ** ((j - 1) // 2)) for j, c in a]
    else:
        x = (t / 2).tan()
        v = a
    return t + sum(c * x**j for j, c in v), 1 + (1 + (1 - 2 * kind) * x * x) / 2 * sum(
        j * c * x ** (j - 1) for j, c in v
    )


def inverse(t, kind):
    # The residual and a derivative lower bound certify each inverse.
    if t.is_zero():
        return Q(0)
    q = t
    for i in range(11):
        y, d = height(q, kind)
        q = (q - (y - t) / d).mid()
        if abs(y - t) < Q(1, 10**32):
            break
    y, d = height(q, kind)
    require(q >= 0 and (kind or q < Q(11, 10)), "inverse branch")
    require(abs(y - t) < Q(1, 10**30), "inverse error")
    return q + pm(3 * abs(y - t))


def greens(x):
    M = 2048
    grid = []
    for j in range(M):
        s = ((2 * j + 1) * arb.pi() / (4 * M)).sin()
        t = inverse(s, 0).sin()
        grid.append((t * t, (K * K - t * t).sqrt(), s / t))
    error = pm(Q(80) / ((4 * M * Q(1, 200)).exp() - 1))
    vals = []
    for j, b in enumerate(x):
        v = b * b - K * K
        if j == 0:
            value = Q(2).log() + sum(((b + w) * r).log() for u, w, r in grid) / M
        else:
            value = sum((b + w).log() - (v + u).log() / 2 for u, w, r in grid) / M
        vals.append(value + error)
    return vals


def panels(t, u, count):
    r = (u - t) / (2 * count)
    roots = [arb.legendre_p_root(8, i, weight=True) for i in range(8)]
    out = []
    for j in range(count):
        for x, w in roots:
            v = t + (2 * j + 1 + x) * r
            g = height(v, 2)[1]
            out.append(((v.cosh() ** 2 - K * K).rsqrt(), w * r * g * 2 / arb.pi()))
    return out


def meanerr(half, radius, B):
    q = half / radius
    require(q < 1, "panel radius")
    return 2 * B * q**16 / (1 - q)


def certificate():
    h = [i * step for i in range(N + 1)]
    x = [(K * K + inverse(t, 1).sinh() ** 2).sqrt() for t in h]
    v = [inverse(t, 2) for t in h]
    L = greens(x)
    require(x[-1] < 13 and v[-1] > Q(14, 5), "tail")
    print("L0", L[0], flush=True)
    mesh = [panels(t, u, 3) for t, u in pairwise(v)]
    blocks = [(u - t) * meanerr((u - t) / 6, Q(1, 16), 10) for t, u in pairwise(v)]
    end = Q(42)
    tail = panels(v[-1], end, 960)
    tailerr = (end - v[-1]) * meanerr((end - v[-1]) / 1920, Q(1, 4), 20) + Q(80) * (-end).exp()
    V = []
    # Matrix acting on the growth bound and concave deficits at the grid heights.
    for i, b in enumerate(x):

        def integrate(data, b=b):
            return sum((p * b).atan() * w for p, w in data)

        J = [integrate(block) + pm(e) for block, e in zip(mesh, blocks)]
        EY = sum(J) + integrate(tail) + pm(tailerr)
        if i == 0:
            M = sum(J[:150])
            low = Q(5, 4) * (Q(5, 4) - (Q(5, 4) * EY - L[0]) / M)
            print("E Y", EY, "E min", M, "H(1.25) >=", low, flush=True)
            require(low > Q(146, 100), "secant")
        U = [j / step for j in J] + [Q(0)]
        V.append([EY - h[i]] + [int(i == j + 1) - U[j] + U[j + 1] for j in range(N)])
    W = arb_mat(V)
    dual = W.transpose().solve(arb_mat(N + 1, 1, [1] + [0] * N))
    scalar = (dual.transpose() * arb_mat(N + 1, 1, L))[0, 0]
    print("dual min", min(z.lower() for z in dual.entries()), "cost", scalar, flush=True)
    require(all(z > Q(1, 2000) for z in dual.entries()), "signs")
    require(scalar > Q(124979232, 10**8) and scalar < Q(124979234, 10**8), "lower bound")
    require(sum(j * abs(c) for j, c in a) <= Q(5963, 10000) + Q(1, 10**36), "slope constants")
    require(height(K.asin(), 0)[0] > 1, "real arc")
    return scalar


if __name__ == "__main__":
    certificate()
