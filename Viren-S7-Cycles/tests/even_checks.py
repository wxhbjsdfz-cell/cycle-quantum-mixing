"""Independent diagnostics for the even-cycle lower bound.

These use floating point at finite sizes. They do not prove an asymptotic
claim or certify an optimal horizon. All tests are deterministic.
"""

import unittest

import numpy as np
from scipy.linalg import expm
from scipy.special import jv, roots_hermitenorm


def position(n, a):
    I = np.eye(n)
    B = np.roll(I, 1, axis=0) + np.roll(I, -1, axis=0)
    return abs(expm(1j * n * a * B / 4)[:, 0]) ** 2


def orders(n, a, offsets, count=20):
    m = n // 2
    q = np.arange(1, 2 * count, 2)[:, None]
    k = np.asarray(offsets)[None, :]
    signs = (-1) ** ((q - 1) * m // 2)
    left = jv(q * m + k, m * a)
    right = jv(q * m - k, m * a)
    return signs * (left + (-1.0) ** k * right)


def h(z, A, D=1.0):
    R = 1 / (z + A**-6)
    return R**1.25 * np.exp(D * (R - 1) - np.logaddexp(0, 2 * D * (R - 2 * A**2)))


def angular(x, A, D=1.0, L=1.01):
    return h(np.sin(x / 2) ** 2, A, D) + L * h(np.cos(x / 2) ** 2, A, D)


def winding_phase(n, q, a):
    b = np.sqrt(a**2 - q**2)
    angle = np.arccos(q / a)
    phi = n * (b - q * angle) / 2 - np.pi / 4
    return b, angle, phi


def kernel_pair(n, p, q, a, A):
    # A direct double angular quadrature for two windings.
    N = 512
    x = np.arange(N) * (2 * np.pi / N)
    H = angular(x[:, None] - x, A) + angular(np.pi + x[:, None] + x, A)
    phases = np.exp(1j * (n // 2) * (np.array([p, q])[:, None] * x - a * np.sin(x)))
    return 2 * n * (phases[0] @ H @ phases[1].conj()) / N**2


def by_frequency(n, p, q, a, A):
    N = 2048
    c = np.fft.fft(angular(2 * np.pi * np.arange(N) / N, A)).real / N
    k = np.arange(-N // 2, N // 2)
    # Remove the two winding signs. They multiply B_pq outside the kernel.
    rows = orders(n, a, k, count=(max(p, q) + 1) // 2)
    prod = rows[(p - 1) // 2] * rows[(q - 1) // 2]
    sign = (-1) ** (((p + q - 2) // 2) * (n // 2))
    return n * sign * np.dot(c[k], prod)


class Even(unittest.TestCase):
    def test_matrix_and_windings(self):
        for n in [4, 6, 8, 10, 12, 22, 30, 32, 48]:
            k = np.arange(-n // 2, n // 2)
            for a in (0.0, 0.81, 1.0, 1.02, 2.4, 3.0, 3.9, 5.01):
                actual = position(n, a)
                predicted = orders(n, a, k).sum(axis=0) ** 2
                np.testing.assert_allclose(actual, predicted, rtol=0, atol=2.0e-13)
                self.assertLess(abs(actual.sum() - 1), 2.0e-13)

    def test_two_grids_and_total_variation(self):
        ratios = np.array([0, 0.7, 1.0, 1.02, 2.3, 3.0, 4.05])
        weights = np.array([1, 17, 11, 21, 9, 32, 9]) / 100
        for n in [4, 6, 10, 14, 22, 36, 50]:
            p = weights @ np.array([position(n, a) for a in ratios])
            err = abs(p - 1 / n).sum() / 2
            r = np.arange(1, n)
            z = np.sin(np.pi * r / n)
            modes = np.fft.fft(p)[1:]
            y = np.sin((np.pi / n) * (2 * np.arange(n) + (r % 2)[:, None]))
            predicted = np.sum(
                weights[:, None]
                * np.cos(n * ratios[:, None, None] * z[None, :, None] * y).mean(axis=2),
                axis=0,
            )
            np.testing.assert_allclose(modes, predicted, rtol=0, atol=2.0e-13)
            self.assertLessEqual(abs(p - 1 / n).max(), err + 1.0e-14)
            self.assertLessEqual(abs(modes).max(), 2 * err + 1.0e-14)

    def test_gaussian_projection(self):
        # Integrate G0 - G1 at complex arguments. Compare with the sum of
        # weighted odd modes computed by direct real angular quadrature.
        D = 1.0
        nodes, weights = roots_hermitenorm(80)
        X = nodes * np.sqrt(2 * D)
        weights *= (X**2 - 2 * D) / (4 * D**2 * np.sqrt(2 * np.pi))
        theta = np.arange(2048) * (2 * np.pi / 2048)
        for n in [6, 8, 12, 20, 32, 46]:
            for a in [0.5, 1.0, 1.49, 2.05, 3.1]:
                t = a * np.sin(theta)
                test = np.exp(-1j * n * t) * t**2 * np.exp(D * t**2)
                exact_modes = np.fft.ifft(test)
                odd = exact_modes[np.arange(1, 22, 2) * n].sum()
                grid = a * np.sin(np.pi * np.arange(2 * n) / n)
                val = np.cos((n + 1j * X[:, None]) * grid)
                weighted = weights @ (val[:, ::2] - val[:, 1::2]).mean(axis=1) / 4
                scale = (1 + a**2) * np.exp(D * a**2)
                self.assertLess(abs(weighted - odd) / scale, 4.0e-14)

    def test_angular_kernel(self):
        # Include diagonals, unequal orders, both parities of m and a front.
        for n in (10, 12, 18, 20):
            for a in (1.0, 1.8, 2.99, 3.0, 4.1):
                for p, q in ((1, 1), (1, 3), (3, 3), (3, 5)):
                    # A is a test parameter of the kernel only. The identity
                    # between the integral and series is valid for any a.
                    direct = kernel_pair(n, p, q, a, 1.42)
                    freq = by_frequency(n, p, q, a, 1.42)
                    self.assertLess(abs(direct - freq), 3.0e-11)

    def test_stationary_diagonal(self):
        A = 1.8
        L = 1.01
        # These are comparisons of individual terms, not finite-size bounds.
        maximum = 0.0
        for a in (1.09, 1.28, 1.55, 1.8):
            for n in (16384, 65538):
                b, t, phi = winding_phase(n, 1, a)
                R = h(1 / a**2, A)
                S = h(1 - 1 / a**2, A)
                front = angular(0, A)
                back = angular(np.pi, A)
                direct = by_frequency(n, 1, 1, a, A)
                lead = (
                    4
                    / (np.pi * b)
                    * (front + R + L * S + (back + S + L * R) * np.cos(2 * phi))
                )
                split = (
                    4
                    / (np.pi * b)
                    * (
                        2 * (back + S + L * R) * np.cos(phi) ** 2
                        + (L - 1) * (h(1, A) - h(0, A) + S - R)
                    )
                )
                scale = 4 / (np.pi * b) * (front + back + (1 + L) * (S + R))
                self.assertLess(abs(lead - split) / scale, 1.0e-14)
                maximum = max(maximum, abs(direct - lead) / scale)
                self.assertLess(abs(direct - lead) / scale, 0.025)
                self.assertLess(abs(angular(2 * t, A) - (S + L * R)) / scale, 1.0e-14)

        print("Largest diagonal discrepancy on the reference scale", maximum)

    def test_phase_necessity(self):
        # A diagonal term alone can be negative. Put its phase at a zero
        # of the leading cosine, keeping the radius close to 2.
        from scipy.optimize import brentq

        A = 2.1
        n = 65536
        turn = int(np.rint(winding_phase(n, 1, 2.0)[2] / np.pi - 0.5))
        a = brentq(
            lambda x: winding_phase(n, 1, x)[2] - np.pi * (turn + 0.5), 1.99, 2.01
        )
        term = by_frequency(n, 1, 1, a, A)
        print("Single diagonal near the node", n, a, term)
        self.assertLess(term, -0.1)

    def test_relative_growth_and_angles(self):
        # Real gap and sensitivity checks at the lower and upper front edges.
        for q in range(3, 48, 2):
            p = np.arange(1, q, 2)[:, None]
            a = q * np.geomspace(1, 30, 150)
            x = np.arcsin(q / a)
            y = np.arcsin(p / a)
            gap = 1 / np.sin((x - y) / 2) ** 2
            self.assertTrue(np.all(gap <= a**2 - (p + q) ** 2 / 4 + 1.0e-8))
        A = 10.0
        angles = np.linspace(0, 2 * np.pi, 8001)
        z = np.sin(angles / 2) ** 2
        R = 1 / (z + A**-6)
        test = h(z, A)
        # An alternative logistic evaluation near the switch, rescaled at
        # the maximum so that both factors remain representable.
        t = np.exp(-abs(R - 2 * A**2))
        val = R**1.25 * t / (1 + t**2)
        np.testing.assert_allclose(
            test * np.exp(1 - 2 * A**2), val, rtol=1e-11, atol=1e-42
        )


if __name__ == "__main__":
    unittest.main()
