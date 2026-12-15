"""Diagnostic tests for Paper VI. These floating-point checks are not proofs."""

import sys
import unittest
from pathlib import Path

import numpy as np
from mesh_integer import certify as integer_certificate
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.optimize import linprog, root
from scipy.special import j0

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from contacts import certify, load_centres
from mesh import shifts
from plot_mesh import profile


def matrix(n):
    A = np.roll(np.eye(n), 1, 0)
    return A + A.T


def positions(n):
    B = matrix(n)
    return lambda t: abs(expm(1j * t * B)[:, 0]) ** 2


def variational(n, data, q, a, chi):
    """Hybrid equation in site coordinates with symmetric two-point noise."""
    case = certify(n, "first", [], data[n])
    t, w = np.array(list(map(float, case["t"]))), np.array(list(map(float, case["w"])))
    T = t[-1]
    alpha = np.array(list(map(float, shifts(n, case)[0])))
    h = n // 2
    s = int(t[0] == 0)
    k = len(t)
    lam, V = np.linalg.eigh(matrix(n))

    def pos(u):
        return abs(V[1 : h + 1] @ (np.exp(1j * u * lam) * V[0])) ** 2

    def average(u):
        return (pos(u - chi / q) + pos(u + chi / q)) / 2

    def interp(u):
        j = np.floor(q * u - a)
        p = q * u - a - j
        return (1 - p) * average((j + a) / q) + p * average((j + 1 + a) / q)

    def F(x):
        m = x[k - s :]
        # Treat the last time as a free continuous parameter.
        rows = (
            ([average(a / q)] if s else [])
            + [interp(u) for u in x[: k - s - 1]]
            + [average(x[k - s - 1])]
        )
        return np.r_[m, 1 - np.sum(m)] @ np.asarray(rows) - 1 / n

    sol = root(F, np.r_[t[s:], w[:-1]], tol=1e-12)
    if np.max(abs(F(sol.x))) > 3e-12:
        raise ArithmeticError("hybrid root")
    phase = (q * t[s:-1] - a) % 1
    # Independent second derivative from the site amplitudes at each contact.
    j = np.arange(n)
    A = matrix(n)
    c = np.asarray(list(map(float, case["dual"])))
    test = c @ np.cos(2 * np.pi * np.outer(np.arange(1, h + 1), j) / n)
    second = []
    for u in t:
        b = expm(1j * u * A)[:, 0]
        second.append(test @ (abs(A @ b) ** 2 - (b.conj() * (A @ A @ b)).real))
    coeff = w * np.asarray(second) / w[-1]
    np.testing.assert_allclose(coeff[s:-1], alpha, rtol=3e-10)
    leading = coeff.sum() * chi**2 + s * coeff[0] * a**2 + alpha @ (phase * (1 - phase))
    return (sol.x[k - s - 1] - T) * q * q - leading


class MeshChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = load_centres()

    def test_dual(self):
        p = positions(7)
        test = np.cos(2 * np.pi * np.outer([1, 2, 3], np.arange(7)) / 7)
        dual = 7 * np.array([467792, -827077, 1000000]) @ test
        self.assertGreater(min(dual @ p(j / 21) for j in range(41)), 38)
        self.assertLess(dual @ p(41 / 21), -400000)

    def test_refuse_short_prefix(self):
        with self.assertRaises(ArithmeticError):
            integer_certificate(7, 21, 0, 0, [18, 19, 39, 40])
        with self.assertRaises(ArithmeticError):
            integer_certificate(7, 21, 0, 0, [18, 19, 40, 40])

    def test_hybrid(self):
        # Actual matrix exponentials for the curvature, eigendecomposition for the solve.
        for n in (3, 5, 7, 9, 11, 13):
            for a, chi in [(0.0, 0.0), (0.65, 0.4)]:
                for q in (250.0, 500.0, 1000.0):
                    self.assertLess(q * abs(variational(n, self.raw, q, a, chi)), 3.0)

    def test_phase(self):
        case = certify(7, "first", [], self.raw[7])
        p = np.linspace(0, 1, 31)
        leading = float(shifts(7, case)[0][0]) * p * (1 - p)
        errors = [np.max(abs(profile(case, m, p) - leading)) for m in (4, 25, 100)]
        self.assertGreater(errors[0], 4 * errors[1])
        self.assertGreater(errors[1], 3 * errors[2])

    def test_residue_average(self):
        for d in range(2, 50):
            for c in [0.0, 0.55, -0.31]:
                x = (np.arange(d) / d + c) % 1
                y = (d * c) % 1
                self.assertAlmostEqual(
                    np.mean(x * (1 - x)), (1 - 1 / d**2) / 6 + y * (1 - y) / d**2, 14
                )

    def test_angular(self):
        # Verify the sign convention and angular-winding error from the matrix.
        for n in (23, 31, 43):
            r = 1.24
            p = positions(n)(r * n / 4)
            y = np.fft.fft(p)
            j = np.arange(1, n // 2 + 1)
            z = j0(n * r * np.sin(np.pi * j / n))
            tail = (
                2
                * np.exp(n * (r * 1.25 - 2 * np.arcsinh(1.25)))
                / (1 - np.exp(-2 * n * np.arcsinh(1.25)))
            )
            self.assertLess(max(abs(y[j] - z)), tail + 2e-14)

    def test_planar(self):
        for s, r, b in [(0.9, 0.03, 17.0), (1.23, 0.04, 7.1), (0.44, 0.8, 3.0)]:
            avg = (
                quad(
                    lambda x, b=b, s=s, r=r: j0(b * abs(s + r * np.exp(1j * x))),
                    0,
                    np.pi,
                    epsabs=1e-12,
                )[0]
                / np.pi
            )
            self.assertAlmostEqual(avg, j0(b * s) * j0(b * r), 13)

    def test_filter(self):
        for eps in [0.009, 0.004, 0.00002]:
            a = eps * 2 ** np.arange(1 + int(np.ceil(np.log2(1 / eps))))
            p = np.diff(np.r_[0.0, 4 * np.sqrt(2 * a)])
            self.assertLess(sum(p / a), 9.66 / np.sqrt(eps))
            for u in np.geomspace(eps, 4, 200):
                self.assertGreaterEqual(p[a <= u].sum() + 1e-13, 4 * np.sqrt(min(1, u)))

    def test_jittered_clock(self):
        # Irregular times and different local observation kernels.
        for n in (7, 11, 17):
            H = 1.26 * n / 4
            p = positions(n)
            grid = np.linspace(0, H, 3 * n + 1)
            t = grid + 0.012 * np.sin(3 * np.arange(len(grid)))
            a = np.clip(t - 0.015, 0, H)
            b = np.clip(t + 0.01, 0, H)
            k = 0.5 + 0.38 * np.cos(5 * grid)
            R = np.asarray([x * p(i) + (1 - x) * p(j) for x, i, j in zip(k, a, b)])
            mat = np.vstack([R.T[1 : n // 2 + 1], np.ones(len(grid))])
            z = np.r_[np.full(n // 2, 1 / n), 1]
            result = linprog(np.zeros(len(grid)), A_eq=mat, b_eq=z, method="highs")
            self.assertTrue(result.success)
            np.testing.assert_allclose(result.x @ R, 1 / n, atol=2e-8, rtol=0)


if __name__ == "__main__":
    unittest.main()
