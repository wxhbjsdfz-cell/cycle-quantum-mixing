"""Independent diagnostics for Paper III.

Direct complex evaluation, integration in the boundary ANGLE instead of
height, and a primal solve. No floating-point result is used by a proof.
"""

import re
import sys
import unittest
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import roots_legendre

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
import periodic


def gauss(n):
    x, w = roots_legendre(n)
    return (x + 1) / 2, w / 2


def table(language=""):
    t = (ROOT / "paper" / ("periodic" + language + ".tex")).read_text()
    block = t.split(r"\midrule")[1].split(r"\bottomrule")[0]
    rows = [list(map(int, re.findall(r"-?\d+", line))) for line in block.strip().splitlines()]
    return np.array(rows, dtype=np.int64)[:, 1:].T.ravel()


def potential(z, weight=None, rate=1.249799):
    if weight is None:
        weight = table() / 1.0e12
    t, W = gauss(480)
    d = 3.0
    D = np.cos(1.1465 / d)
    a = np.arccosh(np.cos(np.sin(t * np.pi / 2) / d) / D)
    v = np.arccosh(np.cos(np.asarray(z, dtype=complex) / d) / D)
    delta = v[..., None]
    green = np.log(np.abs(np.sinh(delta + a) / np.sinh(delta - a))) @ W / 2
    return (
        d * rate * v.real
        - green
        + np.polynomial.polynomial.polyval(np.exp(-2 * v), np.r_[0.0, weight]).real
    )


def by_angle(panels):
    K = 0.9292
    q = -np.array([277, 716, 194, 223, 19, 76]) / 10000.0

    def transform(z):
        return z + np.polynomial.polynomial.polyval(
            np.tan(z / 2), np.column_stack([q * 0, q]).ravel()
        )

    def inverse_im(y):
        return brentq(lambda t: transform(1j * t).imag - y, 0, 5, xtol=1e-15)

    def inverse_side(y):
        return brentq(lambda t: transform(np.pi / 2 + 1j * t).imag - y, 0, 5, xtol=1e-15)

    def inverse_real(s):
        return brentq(lambda t: transform(t) - s, 0, 1.11, xtol=1e-15)

    h = np.arange(361) / 120.0
    t = np.array([inverse_im(y) for y in h])
    R = np.sinh(t) / K
    w = 1j * R / (1 + np.hypot(1, R))
    theta = np.arcsin(K / np.cosh(np.array([inverse_side(y) for y in h])))
    u, W = gauss(640)
    s = np.sin(u * np.pi / 2)
    x = np.array([inverse_real(a) for a in s])
    p = np.sin(x) / (K + np.sqrt(K * K - np.sin(x) ** 2))
    # Blaschke ratios with both signs have equal moduli at the imaginary point.
    G = np.log(np.abs((1 - w[:, None] * p) / (w[:, None] - p)))
    G[0] += np.log(2 * s)
    L = G @ W

    def kernel(angle):
        return 2 / np.pi * np.hypot(1, R[:, None]) / (1 + (R[:, None] * np.sin(angle)) ** 2)

    def y_of_angle(angle):
        return transform(np.pi / 2 + 1j * np.arccosh(K / np.sin(angle))).imag

    # The first panel contains a square-root endpoint. A quadratic substitution
    # regularizes it. The same parametrization is used on all the other panels.
    s, W = gauss(16)
    spans = theta[:-1] - theta[1:]
    x = (theta[:-1, None] - spans[:, None] * s**2).ravel()
    y = y_of_angle(x)
    weights = kernel(x) * (spans[:, None] * (2 * s * W)).ravel()
    u = (y - np.repeat(h[:-1], len(s))) * 120
    left = (weights * (1 - u)).reshape(len(h), -1, len(s)).sum(axis=2)
    right = (weights * u).reshape(len(h), -1, len(s)).sum(axis=2)
    T = np.zeros((len(h), len(h)))
    T[:, :-1] = left
    T[:, 1:] += right
    EY = weights @ y
    # The unbounded tail has constant interpolant. Integrate in log angle.
    # Keep each log-angle span at most one. A single long panel was
    # sensitive to rounding errors in the endpoint weights.
    x, W = gauss(16)
    x = (np.arange(panels)[:, None] + x).ravel() / panels
    W = np.tile(W, panels) / panels
    a = theta[-1] * np.exp(-44 * x)
    tail = kernel(a) * (44 * a * W)
    EY += tail @ y_of_angle(a)
    T[:, -1] += tail.sum(axis=1)
    mat = np.eye(len(h)) - T
    mat[:, 0] = EY - h
    answer = np.linalg.solve(mat, L)
    return answer[0], EY[0], np.max(abs(mat @ answer - L))


class Limit(unittest.TestCase):
    def test_rounded_table(self):
        self.assertEqual(len(table()), 40)
        for i, m in enumerate(table(), 1):
            self.assertTrue(periodic.C[i].contains(periodic.Q(int(m), 10**12)))
        np.testing.assert_array_equal(table(), table("-zh"))

    def test_series(self):
        a = np.array([float(x) for x in periodic.coeffs()])
        k = np.arange(len(a))
        x = np.array([0.11, 0.57, 0.92, 1.0, 1.14, 1.4, 1.6, 2.4, 3.2, 4.69])
        for y in [0.05, 0.1, 0.37, 1.0, 1.5, 2.0, 4.0]:
            V = potential(np.r_[0, x] + 1j * y)
            gap = (1 - np.cos(np.outer(2 * x / 3, k))) @ (a * np.exp(-2 * y * k / 3))
            np.testing.assert_allclose(gap, V[0] - V[1:], rtol=0, atol=2.0e-12)
            self.assertGreater(gap.min(), 0)

    def test_witness_sensitivity(self):
        # A decrease in slope without retuning the same coefficients violates
        # the horizontal maximum already on the real axis.
        d = 3
        D = np.cos(1.1465 / d)
        x = d * np.arccos(D * np.cos(1.7722 / 2))
        z = np.array([0.0, x])
        # The Green kernel at zero has a logarithm. Only its slope dependence
        # enters the change. Use a corrected quadrature for the base value.
        s, W = gauss(500)
        c = np.cos(np.sin(np.pi * s / 2) / d)
        u = np.sqrt(c * c - D * D) / c
        K = np.sin(1.1465 / d)
        Hterm = (
            np.log((K + u) * 2 * d * c / (D * np.sinc(np.sin(np.pi * s / 2) / (d * np.pi)))) @ W
        )
        v = np.arccosh(np.cos(z / d).astype(complex) / D)
        const = (
            np.polynomial.polynomial.polyval(np.exp(-2 * v), np.r_[0.0, table() / 1e12])
        ).real

        def margin(rate):
            return d * rate * v[0].real - Hterm + const[0] - const[1]

        self.assertGreater(margin(1.249799), 7.0e-6)
        self.assertLess(margin(1.249789), 0.0)

    def test_disk_from_angle(self):
        coarse, _, _ = by_angle(44)
        cost, expectation, res = by_angle(88)
        self.assertLess(abs(cost - coarse), 1.0e-13)
        print("Independent angle quadrature and primal solve", cost, expectation, res)
        self.assertLess(abs(cost - 1.2497923256385), 1.0e-13)
        self.assertLess(abs(expectation - 1.0112425514796), 1.0e-13)
        self.assertLess(res, 1.0e-11)


if __name__ == "__main__":
    unittest.main()
