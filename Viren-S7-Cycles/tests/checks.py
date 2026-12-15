"""Additional falsification tests, independent of the proof certificates.

Run from the problem directory with python3 tests/checks.py -v.
The finite-dimensional cross-checks exercise formulas, not theorems at infinity.
"""

import itertools
import math
import sys
import unittest
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sy
from flint import ctx, fmpq
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.special import jv

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "code"))
import bounds
import check_orbits
import coefficients
import grid_check
import grid_search


def adjacency(n):
    a = np.eye(n)
    return np.roll(a, 1, axis=0) + np.roll(a, -1, axis=0)


def direct(n, t):
    u = expm(1j * t * adjacency(n))
    return abs(u) ** 2


def angular_response(n, r, t):
    return np.mean(
        np.cos(4 * t * np.sin(np.pi * r / n) * np.sin(np.pi * (2 * np.arange(n) + r) / n))
    )


class Dynamics(unittest.TestCase):
    def test_matrix_and_windings(self):
        for n in [3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 21, 30, 31]:
            for t in [0, math.pi / 4, n / 4, 0.4 * n, 1.75 * n]:
                u = expm(1j * t * adjacency(n))
                p = abs(u) ** 2
                np.testing.assert_allclose(u.conj().T @ u, np.eye(n), atol=3e-13, rtol=0)
                np.testing.assert_allclose(p.sum(1), 1, atol=2e-13, rtol=0)
                for k in range(n):
                    np.testing.assert_allclose(p[:, k], np.roll(p[:, 0], k), atol=3e-13, rtol=0)
                    orders = k + n * np.arange(-25, 26)
                    amp = np.sum((1j ** (orders % 4)) * jv(orders, 2 * t))
                    self.assertLess(abs(amp - u[k, 0]), 3e-13)
                spectrum = np.fft.fft(p[:, 0])
                for r in range(n):
                    z = 4 * t * math.sin(math.pi * r / n)
                    self.assertLess(abs(spectrum[r] - angular_response(n, r, t)), 4e-13)
                    s = jv(0, z) + 2 * sum(
                        (-1) ** (q * r) * jv(q * n, z) for q in range(1, 40) if q * n % 2 == 0
                    )
                    self.assertLess(abs(spectrum[r] - s), 4e-13)

    def test_special_laws(self):
        for j in range(6):
            np.testing.assert_allclose(
                direct(4, math.pi / 4 + j * math.pi / 2), 0.25, atol=1e-13, rtol=0
            )
        # Get c numerically from the cubic and solve for the weights directly
        # in position space, without using the closed-form weights.
        c = min(np.roots([25, 34, 7, -3]).real)
        z = (25 * c * c - 16 * c - 24) / 18
        last = math.acos(c)
        pair = [(2 - math.sqrt(6) + s * math.sqrt(10)) / 4 for s in (1, -1)]
        for nodes in ([0, math.acos(z), last], np.arccos(pair)):
            v = np.column_stack([direct(6, t)[:, 0] for t in nodes])
            weights = np.linalg.lstsq(v, np.ones(6) / 6, rcond=None)[0]
            self.assertGreater(min(weights), 0.01)
            self.assertAlmostEqual(sum(weights), 1, 12)
            np.testing.assert_allclose(v @ weights, 1 / 6, atol=4e-14, rtol=0)
        self.assertLess(last, math.acos(pair[-1]))
        self.assertAlmostEqual(last, 2.6957875757324487, 12)
        self.assertAlmostEqual(math.acos(pair[-1]), 2.6973626544870257, 12)

    def test_grid_conventions(self):
        ctx.prec = 192
        for n in [3, 5, 6, 7, 8, 10, 11, 12, 15, 18, 20, 21, 24]:
            for step in [1, fmpq(1, 2)]:
                first = grid_search.columns(n, 8, step)
                second = grid_check.responses(n, 8, step)
                for j in [0, 1, 5, 8]:
                    row = direct(n, j if step == 1 else j / 2)[:, 0]
                    np.testing.assert_allclose(
                        list(map(float, first[j])),
                        np.fft.fft(row)[1 : n // 2 + 1].real * n,
                        atol=2e-12,
                        rtol=0,
                    )
                    np.testing.assert_allclose(
                        list(map(float, second[j])), row[1 : n // 2 + 1] * n - 1, atol=2e-12, rtol=0
                    )

    def test_bad_certificates_fail(self):
        ctx.prec = 256
        n, p, d = next(row for row in grid_check.read(BASE / "data/integer.txt") if row[0] == 8)
        grid_check.check(n, p, d)
        with self.assertRaises(ArithmeticError):
            grid_check.check(n, list(range(5)), d)
        # Prefix contains no positive rule. Replacing the selected dual basis
        # by the first h columns fails to give the required sign in this case.
        with self.assertRaises(ArithmeticError):
            grid_check.check(n, p, list(range(4)))
        n, ids = next(row for row in check_orbits.load() if row[0] == 12)
        val = [s for i in ids for s in check_orbits.slow_scores(n, i)]
        check_orbits.verify_row(n, ids, val)
        with self.assertRaises(ValueError):
            check_orbits.verify_row(n, ids, [0] * len(val))

    def test_orbits_by_cosines(self):
        # Independent check of all proper divisors via pairwise phase differences.
        for n in [3, 5, 6, 8, 12, 21, 24, 30, 35, 42, 60, 84, 105]:
            j = 19
            a = check_orbits.phases(n, j)
            two_cos = (2, 1, -1, -2, -1, 1)
            corr = [sum(two_cos[(a[(k + r) % n] - a[k]) % 6] for k in range(n)) for r in range(n)]
            all_div = [d for d in range(1, n) if n % d == 0]
            self.assertEqual(
                [sum(corr[d::d]) for d in all_div], [2 * x for x in check_orbits.slow_scores(n, j)]
            )
            expect = [sum(1 for i in range(n) if 2 * i % d == 0 and 2 * i % n) for d in all_div]
            self.assertEqual(check_orbits.baseline(n), expect)


def exact_labels(n):
    """Use remainders modulo Phi_M. No prime slicing and no numerical zero tests."""
    m = math.lcm(n, 2)
    x = sy.Symbol("x")
    phi = sy.Poly(sy.cyclotomic_poly(m, x), x)
    count = (m + 3) // 4
    labels = []
    for j in range(count):
        k = j if n % 4 == 0 else 2 * j
        rem = sy.Poly(x**k + x ** ((-k) % m), x).rem(phi)
        v = tuple(int(rem.nth(i)) for i in range(phi.degree()))
        labels.extend([v, tuple(-a for a in v)])
    return labels


def minima(n, upto):
    labels = exact_labels(n)
    base = 1 + 2 * upto * max(abs(x) for v in labels for x in v)
    keys = [sum(z * base**i for i, z in enumerate(v)) for v in labels]
    out = {}
    for d in range(1, upto + 1):
        rel = set()
        for v in itertools.combinations_with_replacement(range(len(labels)), d):
            if sum(keys[i] for i in v):
                continue
            if any((i ^ 1) in v for i in v):
                continue
            # Exact zero sum has passed. Reject any proper vanishing submultiset.
            if any(s in out[j] for j in range(3, d // 2 + 1) for s in itertools.combinations(v, j)):
                continue
            rel.add(v)
        out[d] = rel
    return out


def convolve(a, b):
    res = defaultdict(int)
    for j, c in a.items():
        for k, d in b.items():
            res[tuple(x + y for x, y in zip(j, k))] += c * d
    return res


class Combinatorics(unittest.TestCase):
    def test_small_cyclotomic_relations(self):
        sizes = [(n, 6) for n in range(3, 25)] + [
            (30, 6),
            (36, 6),
            (42, 6),
            (60, 6),
            (84, 4),
            (90, 4),
            (105, 3),
        ]
        for n, limit in sizes:
            L = (math.lcm(2, n) + 3) // 4
            upper, _ = bounds.inventory(L, n % 3 == 0)
            rec = minima(n, limit)
            self.assertFalse(rec[1] or rec[2])
            for d in range(3, limit + 1):
                self.assertLessEqual(len(rec[d]), upper[d], (n, d))
            for d, cap in [(3, 2), (4, 4)]:
                counts = Counter(i for row in rec.get(d, []) for i in set(row))
                self.assertLessEqual(max(counts.values(), default=0), cap, (n, d))
            if n == 60:
                self.assertTrue(rec[3] and rec[4])
                self.assertTrue(any(len(set(x)) == 2 for x in rec[3]))

    def test_laurent_expansion(self):
        # Form (100 - 60T + 7T^2)^2 by ordinary Laurent multiplication.
        for L, sector in [(3, -1), (4, -1), (3, 1), (4, 0)]:
            z = (0,) * L
            e = [tuple(int(j == k) for j in range(L)) for k in range(L)]
            q = defaultdict(int)
            for i in range(L):
                for j in range(L):
                    if sector < 0:
                        q[tuple(t - u for t, u in zip(e[i], e[j]))] += 1
                    elif (i - j) % 2 == 0:
                        for a, b in itertools.product((-1, 1), repeat=2):
                            q[tuple(a * t + b * u for t, u in zip(e[i], e[j]))] += 1
            den = L if sector < 0 else 2 * L
            y = defaultdict(int)
            y[z] += 100 * den**2
            for k, v in q.items():
                y[k] -= 60 * den * v
            for k, v in convolve(q, q).items():
                y[k] += 7 * v
            test = convolve(y, y)
            patterns = {}
            for k, v in test.items():
                group = lambda g: tuple(sorted([abs(x) for x in g if x], reverse=True))
                a, b = (group(k), ()) if sector < 0 else (group(k[::2]), group(k[1::2]))
                key = a, b
                if key not in patterns:
                    patterns[key] = coefficients.numerator(L, sector, a, b)
                self.assertEqual(patterns[key], Fraction(v * L**4, den**4 * 4136))


class Analytic(unittest.TestCase):
    def test_slit_in_angle_coordinates(self):
        """A floating-point check by Poisson integration in the boundary angle.

        No survival functions, no panel rule and no Arb. The first column
        integrates the exact height, while the other columns integrate hat
        functions separately. This test is an independent diagnostic only.
        """
        K = 0.9115
        H = np.arange(51) / 20
        J = np.arcsin(K / np.cosh(H))
        dt = 0.05

        def height(u):
            return math.acosh(max(1, K / math.sin(u)))

        A = []
        rhs = []
        for i, h in enumerate(H):
            a = math.sinh(h)
            t = a / (K + math.hypot(K, a))

            def poisson(u, t=t):
                # Pair boundary points near i and -i on both sides.
                w = 2 * t * math.cos(u)
                return (1 - t * t) / math.pi * (1 / (1 + t * t - w) + 1 / (1 + t * t + w))

            def greens(u, t=t):
                s = math.sin(math.sin(u))
                z = s / (K + math.sqrt(K * K - s * s))
                return 2 / math.pi * math.log(abs((1 - 1j * t * z) / (1j * t - z)))

            rhs.append(quad(greens, 0, math.pi / 2, epsabs=2.0e-12)[0])
            row = np.zeros(len(H))
            means = 0.0
            for j in range(50):
                m = quad(poisson, J[j + 1], J[j], epsabs=1.0e-13)[0]
                y = quad(
                    lambda u: height(u) * poisson(u), J[j + 1], J[j], epsabs=1.0e-13, epsrel=1.0e-12
                )[0]
                means += y
                right = (y - H[j] * m) / dt
                row[j] -= m - right
                row[j + 1] -= right
            row[-1] -= quad(poisson, 0, J[-1], epsabs=1.0e-13)[0]
            means += quad(lambda u: height(u) * poisson(u), 0, J[-1], epsabs=2.0e-12)[0]
            row[i] += 1
            row[0] = means - h
            A.append(row)
        dual = np.linalg.solve(np.array(A).T, np.eye(len(H))[0])
        self.assertGreater(float(min(dual)), 0.005)
        self.assertAlmostEqual(float(dual @ rhs), 1.24965340083804, 8)

    def test_saddle_and_winding_bounds(self):
        # Sample off-axis points around the shallowest local minimum.
        # Only the algebraic elimination and Arb checks in disk.py certify signs.
        p = np.linspace(0.001, 4.0, 149)
        q = np.linspace(0.0, 5.0, 201)[:, None]
        w = p - 1j * q
        t = np.sqrt(1 - w * w)
        h = np.hypot(1, q)
        loss = h - t.real + np.log(abs(1 + t) / (1 + h))
        diff = np.arcsinh(q) - abs(np.arcsin(w).imag) + 1.3584 * loss
        self.assertGreater(float(diff.min()), 0)


if __name__ == "__main__":
    unittest.main()
