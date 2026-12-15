"""Exchange method to locate a periodic potential. The proof is a separate calculation."""

import numpy as np
import scipy.optimize as so


def generate(B, d, L, n):
    """Return rows in the coordinates (constant, R, q_1, ..., q_L)."""
    D = np.cos(B / d)
    K = np.sin(B / d)
    y = np.sqrt(
        K * K - np.sin((ts := np.sin((np.arange(n) + 0.5) * np.pi / (2 * n))) / d) ** 2
    ) / np.cos(ts / d)
    j = np.arange(1, L + 1)

    def f(z):
        z = np.array(z, complex)
        v = np.arccosh(np.cos(z / d) / D)
        a = np.tanh(v)
        J = 0.5 * np.mean(np.log(np.abs((a[..., None] + y) / (a[..., None] - y))), axis=-1)
        J = np.where(z == 0, J + np.log(2) * 0.5 / n, J)
        return np.concatenate(
            [-J[..., None], v.real[..., None], np.exp(-2 * v[..., None] * j).real], axis=-1
        )

    def norm(t):
        return np.column_stack(
            [
                -np.mean(
                    y / (np.sin(t[:, None] / 2) ** 2 + np.cos(t[:, None] / 2) ** 2 * y**2),
                    axis=-1,
                ),
                t * 0.0 + 1,
                -2 * j * np.cos(t[:, None] * j),
            ]
        )

    return f, norm, K, D


def search(d=3, L=40, A=1.249799, B=1.1465, rounds=18, mu=1.0):
    X = d * np.pi / 2
    f, norm, _K, D = generate(B, d, L, 384)
    j = np.arange(1, L + 1)
    P0 = np.r_[1, A * d]
    normbase = f(0j)

    def mat_free(t):
        return normbase - np.column_stack([0 * t, 0 * t, np.cos(t[:, None] * j)])

    def mat_gap(k):
        return normbase - f(d * np.arccos(D * np.cosh(k)))

    def mat_z(z):
        return f(1j * np.imag(z)) - f(z)

    def weight(y):
        return np.exp(-2 * y / d) * (
            1 + 30 * np.maximum(1 - y / 0.024, 0) + np.maximum(1 - y / 0.09, 0)
        )

    def m_z(z):
        return mat_z(z) / np.asarray(weight(np.imag(z)))[..., None]

    a = []
    theta = np.linspace(0, np.pi, 320)
    a.extend([norm(theta) / 250, mat_free(theta) / 26, mat_gap(np.linspace(0, 0.15, 70)) / 26])

    def mesh(y):
        x = np.r_[0.42, 0.6, np.linspace(1.24, 1.67, 20), np.linspace(1.7, X, 26)]
        return m_z(x + 1j * y)

    for y in np.r_[
        0.002,
        0.007,
        0.011,
        0.016,
        0.019,
        0.024,
        0.034,
        0.05,
        0.068,
        0.1,
        0.15,
        0.24,
        0.32,
        0.445,
        0.6,
        0.8,
        1.0,
        1.25,
        1.57,
        1.87,
        2.2,
        2.7,
        3.2,
        4.0,
        5.0,
        7.0,
        10.0,
    ]:
        a.append(mesh(y))
    mat = np.vstack(a)

    def sol(mat):
        # Maximize a common scaled slack. The final L auxiliary variables
        # majorize |q_j|, used for a small smoothness penalty.
        Y = np.c_[-mat[:, 2:], np.ones(len(mat)), np.zeros((len(mat), L))]
        p = np.c_[np.eye(L), np.zeros(L), -np.eye(L)]
        t = np.r_[mat[:, :2] @ P0, np.zeros(2 * L)]
        r = so.linprog(
            np.r_[np.zeros(L), -1.0, mu * 8e-10 * j**2],
            A_ub=np.vstack([Y, p, p - 2 * np.c_[np.eye(L), np.zeros((L, L + 1))]]),
            b_ub=t,
            bounds=[(None, None)] * (L + 1) + [(0, None)] * L,
            options={
                "primal_feasibility_tolerance": 1e-10,
                "dual_feasibility_tolerance": 1e-10,
            },
        )
        if not r.success:
            raise RuntimeError(r.message)
        return np.r_[P0, r.x[:L]], r.x[L], mu * (abs(r.x[:L]) @ j**2)

    theta = np.linspace(0, np.pi, 6001)
    theta2 = np.linspace(0, 0.15, 1001)
    mm = [
        (lambda x: norm(x) / 250, theta),
        (lambda x: mat_free(x) / 26, theta),
        (lambda x: mat_gap(x) / 26, theta2),
    ]
    tables = [f1(t) for f1, t in mm]

    def locate1(P):
        # Locate minima on the extra arc and in the gap.
        for (f1, t), table in zip(mm, tables):
            V = table @ P
            for i in np.where((V[1:-1] < V[:-2]) & (V[1:-1] <= V[2:]))[0] + 1:
                p = so.minimize_scalar(
                    lambda u, f1=f1: (f1(np.array([u])) @ P)[0],
                    bounds=(t[i - 1], t[i + 1]),
                    method="bounded",
                    options={"xatol": 1e-12},
                )
                yield f1(np.array([p.x]))[0]

    ys = np.r_[
        0.002,
        0.006,
        0.01,
        0.014,
        0.018,
        0.023,
        0.03,
        0.04,
        0.065,
        0.09,
        0.128,
        0.2,
        0.28,
        0.4,
        0.54,
        0.72,
        1,
        1.24,
        1.54,
        1.86,
        2.45,
        3,
        3.8,
        4.6,
        6,
        8,
    ]
    xs = np.r_[0.42, 0.6, np.linspace(1.22, 1.66, 100), np.linspace(1.67, X, 140)]
    tensor = np.stack([m_z(xs + y * 1j) for y in ys])

    def locate2(P):
        # Refine sampled minima in the upper half-plane.
        T = tensor @ P

        def g(u):
            return float(m_z(u[0] + 1j * u[1]) @ P)

        points = set()
        for y, V in zip(ys, T):
            M = np.where(np.r_[True, V[1:] < V[:-1]] & np.r_[V[:-1] <= V[1:], True])[0]
            for i in M:
                if V[i] > 5.0e-5:
                    continue
                x = xs[i]
                bnds = [(0.42, X), (0.001, 7.0)]
                ss = np.array(
                    [
                        [x, min(y, 6.9)],
                        [x - 0.001 if x > 0.5 else x + 0.001, min(y, 6.9)],
                        [x, min(y + 0.004, 6.98)],
                    ]
                )
                if ss[0, 1] == ss[2, 1]:
                    continue
                res = so.minimize(
                    g,
                    ss[0],
                    method="Nelder-Mead",
                    bounds=bnds,
                    options={"xatol": 1.0e-7, "fatol": 1e-12, "initial_simplex": ss},
                )
                mark = tuple(np.round(res.x, 5))
                if mark in points:
                    continue
                points.add(mark)
                yield m_z(res.x[0] + 1j * res.x[1])

    best = -np.inf
    answer = None
    for it in range(rounds):
        P, v, cost = sol(mat)
        rows = np.array([*locate1(P), *locate2(P)])
        gaps = rows @ P
        print(
            "d",
            d,
            "L",
            L,
            "it",
            it,
            "rows",
            len(mat),
            f"margin {1e6 * v:.4f}, tested {1e6 * gaps.min():.4f} (1e-6)",
            "cost",
            round(cost, 2),
            flush=True,
        )
        if gaps.min() > best:
            best = gaps.min()
            answer = P[2:].copy()
        if gaps.min() > v - 1e-9:
            break
        mat = np.vstack([mat, rows[gaps < v + 2e-9]])
    if answer is None:
        raise RuntimeError("No trial completed")
    return np.rint(answer * 1.0e12).astype(np.int64)


if __name__ == "__main__":
    print("Trial integers in increasing order of j")
    print(search().tolist())
    print("Candidate only. The proof checks the fixed table in periodic.py.")
