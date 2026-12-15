"""Diagnostics for the constructions in Paper V. No all-length conclusion uses sampling."""

import csv
import math
import sys
import unittest
from pathlib import Path

import numpy as np
from scipy.linalg import expm
from scipy.optimize import root

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "code"))
from contacts import certify, contacts, load_centres


class SparseChecks(unittest.TestCase):
    def test_branches(self):
        for n in [3, 5, 7, 9, 11, 15, 21, 23, 25, 27, 33, 35, 45, 55, 65]:
            h = n // 2
            j = np.arange(n)
            r = np.arange(1, h + 1)
            z = 2 * np.cos((2 * np.pi / n) * np.outer(j, r))
            for a in (1, 2, 4):
                q = np.exp((2j * np.pi / n) * (a * j * j % n))
                product = q[(r[:, None] + j) % n] * q.conj()
                np.testing.assert_allclose(product.sum(axis=1), 0, atol=2e-12)
                # Differentiate each time phase inside the original sum.
                d = (
                    1j
                    / n
                    * np.sum(
                        product[:, :, None] * (z[(r[:, None] + j) % n] - z[None, :, :]),
                        axis=1,
                    )
                )
                freq = 2 * a * r % n
                selected = r == np.minimum(freq, n - freq)[:, None]
                pred = 2 * np.sin(2 * np.pi * (a * r**2 % n) / n)[:, None] * selected
                np.testing.assert_allclose(d, pred, atol=1e-12)
                self.assertEqual(
                    np.linalg.matrix_rank(d, tol=1e-8), int(sum(r * r % n != 0))
                )

    def test_rank_loss(self):
        # The literal velocity in the 23-site example. The exact rank test is
        # separate from this calculation at machine precision.
        n = 23
        j = np.arange(n)
        l = sum(2 * np.cos(2 * np.pi * d * j / n) for d in (1, 3, 4))
        A = []
        for a in range(1, 12):
            q = np.exp((2j * np.pi / n) * (a * j * j % n))
            A.append(
                [
                    np.sum(1j * (np.roll(l, -r) - l) * np.roll(q, -r) * q.conj()).real
                    / n
                    for r in range(1, 12)
                ]
            )
        self.assertEqual(np.linalg.matrix_rank(A, tol=1e-9), 10)
        # Nearby branches with the same target restore rank.
        y = np.arange(1.0, 12.0) * 1e-5
        A = []
        for a in range(1, 12):
            q = np.exp((2j * np.pi / n) * (a * j * j % n))

            def phase(v, q=q):
                return q * np.exp(1j * np.r_[0, v, v[::-1]])

            def output(v, phase=phase):
                f = phase(v)
                return np.array(
                    [np.vdot(f, np.roll(f, -r)).real / n for r in range(1, 12)]
                )

            v = root(lambda v, output=output: output(v) - y, np.zeros(11), tol=1e-11).x
            np.testing.assert_allclose(output(v), y, atol=1e-12)
            f = phase(v)
            A.append(
                [
                    np.sum(1j * (np.roll(l, -r) - l) * np.roll(f, -r) * f.conj()).real
                    / n
                    for r in range(1, 12)
                ]
            )
        self.assertEqual(np.linalg.matrix_rank(A, tol=1e-8), 11)

    def test_rejection(self):
        raw = load_centres()
        for n in (5, 7, 15, 27):
            with self.assertRaises(ArithmeticError):
                wrong = raw[n][:]
                wrong[0] += 2 ** (4 * n + 130)
                certify(n, "first", [], wrong)
            with self.assertRaises(ArithmeticError):
                x = certify(n, "first", [], raw[n])
                x["dual"] = [-v for v in x["dual"]]
                contacts(n, x)

    def test_local_variation(self):
        with (HERE / "data" / "deadlines.csv").open(encoding="ascii") as f:
            table = {int(r["n"]): r for r in csv.DictReader(f)}
        raw = load_centres()
        for n in (5, 7, 9, 11):
            out = certify(n, "first", [], raw[n])
            h = n // 2
            k = h // 2 + 1
            s = h + 1 - k
            x = np.asarray([float(v) for v in out["x"]])
            A = np.roll(np.eye(n), 1, axis=1) + np.roll(np.eye(n), -1, axis=1)

            def dist(z, A=A, k=k, s=s):
                times = np.r_[np.zeros(k - s), z[:s]]
                weights = np.r_[z[s:], 1 - sum(z[s:])]
                return sum(
                    w * np.abs(expm(1j * t * A)[:, 0]) ** 2
                    for t, w in zip(times, weights)
                )

            rec = table[n]
            e = np.zeros(n)
            for col, sign in [("plus", 1), ("minus", -1)]:
                j = int(rec[col])
                e[j] += sign / 2
                e[-j] += sign / 2
            np.testing.assert_allclose(dist(x), np.full(n, 1 / n), atol=2e-14, rtol=0)

            def slope(eps, dist=dist, n=n, e=e, x=x, s=s):
                goal = 1 / n + eps * e
                sol = root(lambda z: (dist(z) - goal)[1 : len(x) + 1], x, tol=1e-12)
                np.testing.assert_allclose(dist(sol.x), goal, atol=2e-13, rtol=0)
                return eps / (x[s - 1] - sol.x[s - 1])

            # The truncation error in a difference quotient is first order.
            self.assertAlmostEqual(
                (2 * slope(1e-7) - slope(2e-7)) / float(rec["slope"]), 1, places=6
            )

    def test_clock_noise(self):
        raw = load_centres()
        # Symmetric binary jitter, then a skew law still of mean zero.
        for n in (3, 5, 7, 9, 11):
            out = certify(n, "first", [], raw[n])
            contacts(n, out)
            A = np.roll(np.eye(n), 1, axis=1) + np.roll(np.eye(n), -1, axis=1)
            eigenvalue, eigenvector = np.linalg.eigh(A)
            x = np.array([float(u) for u in out["x"]])
            h = n // 2
            k = h // 2 + 1
            s = h + 1 - k
            for eps, prob in (([-1, 1], [0.5, 0.5]), ([-1, -0.5, 1], [0.2, 0.4, 0.4])):
                var = np.dot(prob, np.square(eps))
                expect = float(out["zeta"]) + var * float(out["kappa"])

                def extrapolate(
                    delta, params=(n, h, k, s, eps, prob, eigenvalue, eigenvector, x)
                ):
                    n, h, k, s, eps, prob, eigenvalue, eigenvector, x = params

                    def equations(z):
                        t = np.r_[[delta] * (k - s), z[:s]]
                        w = np.r_[z[s:], 1 - sum(z[s:])]
                        goal = np.zeros(n)
                        for p, shift in zip(prob, eps):
                            phases = np.exp(
                                1j * np.outer(eigenvalue, t + delta * shift)
                            )
                            amps = eigenvector @ (eigenvector[0, :, None] * phases)
                            goal += p * (np.abs(amps) ** 2 @ w)
                        return goal[1 : h + 1] - 1 / n

                    sol = root(equations, x, tol=1e-11)
                    self.assertLess(np.max(abs(equations(sol.x))), 5e-14)
                    return (sol.x[s - 1] - x[s - 1]) / delta**2

                a, b, c = (extrapolate(delta) for delta in (0.004, 0.002, 0.001))
                self.assertLess(abs((8 * c - 6 * b + a) / 3 - expect), 3e-6)

    def test_radial_identity(self):
        # Test the angular alias series without involving any optimal times.
        from scipy.special import jv

        for n in (3, 5, 11, 29):
            h = n // 2
            scale = 4 * np.sin(np.pi * np.arange(1, h + 1) / n)
            frequencies = np.outer(scale, np.sin(np.pi * np.arange(n) / n))
            for t in (0.35, 0.27 * n, 0.65 * n):
                z = frequencies * t
                mean = np.cos(z).mean(axis=1)
                d = -(frequencies * np.sin(z)).mean(axis=1)
                dd = -(frequencies**2 * np.cos(z)).mean(axis=1)
                v = dd + d / t + scale**2 * mean
                series = sum(
                    2 * (m / t) ** 2 * jv(m, scale * t)
                    for m in range(2 * n, 32 * n, 2 * n)
                )
                np.testing.assert_allclose(v, series, atol=6e-14, rtol=1e-11)

    def test_power_sums(self):
        # The first several aliased terms test the sign and scaling.
        for n in (3, 5, 9, 13):
            for l in range(1, 3 * n + 1):
                q = math.comb(2 * l, l) + sum(
                    2 * (-1) ** i * math.comb(2 * l, l - i * n)
                    for i in range(1, l // n + 1)
                )
                mean = np.mean(np.sin(np.pi * np.arange(n) / n) ** (2 * l))
                self.assertAlmostEqual(q / 4**l, mean, places=12)


if __name__ == "__main__":
    unittest.main()
