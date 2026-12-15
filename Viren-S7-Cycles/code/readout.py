"""Deterministic floating-point illustration of two bounded-time protocols.

Theoretical results do not depend on these numbers. Use --regenerate to
write the reference CSV. With no flags, run a short consistency check.
"""

import argparse
import csv
import math
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.special import roots_legendre

ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT / "data" / "protocols.csv"
FIELDS = ["n", "protocol", "tv", "scaled_tv", "quadrature_mass_error", "refinement_l1"]
SIZES = [2**j - d for j in range(5, 13) for d in (1, 0)]


@lru_cache(maxsize=32)
def rule(order):
    return roots_legendre(order)


def nodes(lo, hi, order):
    z, w = rule(order)
    return (lo + hi) / 2 + z * (hi - lo) / 2, w * (hi - lo) / 2


def bump(z):
    x = np.maximum(0.0, 1 - z * z)
    return np.exp(-1 / np.maximum(x, 1e-100))


def band(n, protocol):
    if protocol == "critical":
        h = n ** (-2 / 3)
        return 1 - 2 * h, 1 - h
    if protocol == "extended":
        return 0.75, 1.25
    raise ValueError(protocol)


def density(a, lo, hi, protocol, order):
    """a = B R. Substitute u=sqrt(B^2-a^2) in the radial density."""
    w0, w1 = nodes(-1, 1, order)
    norm = w1 @ bump(w0)
    u0 = np.sqrt(np.maximum(0, lo * lo - a * a))
    u1 = np.sqrt(np.maximum(0, hi * hi - a * a))
    u, w = nodes(u0[:, None], u1[:, None], order)
    b = np.hypot(u, a[:, None])
    z = (2 * b - (hi + lo)) / (hi - lo)
    g = bump(z) * (2 / (hi - lo)) / norm
    if protocol == "extended":
        g *= b
    return a * np.sum(w * g / b**2, axis=1)


def propagate(n, a, w):
    # Adjacency spectral formula. Only Fourier characters enter the FFT.
    c = np.cos(2 * np.pi * np.arange(n) / n)
    row = np.zeros(n)
    for start in range(0, len(a), 48):
        arg = (n * 0.5) * a[start : start + 48, None] * c
        u = np.fft.ifft(np.exp(1j * arg), axis=1)
        row += w[start : start + 48] @ (u.real**2 + u.imag**2)
    return row


def run(n, protocol, refine=0):
    lo, hi = band(n, protocol)
    row = np.zeros(n)
    for x, y in [(0.0, lo), (lo, hi)]:
        m = math.ceil(n * (y - x) * (0.42 + 0.16 * refine)) + 128 + refine * 56
        a, w = nodes(x, y, m)
        w *= density(a, lo, hi, protocol, 144 + 48 * refine)
        row += propagate(n, a, w)
    err = abs(float(row.sum()) - 1)
    return row / row.sum(), err


def direct(n, protocol):
    # Integrate in (B,theta) instead of a. Independent check for small n.
    lo, hi = band(n, protocol)
    z, w = nodes(-1, 1, 96)
    b = (hi + lo + (hi - lo) * z) / 2
    w *= bump(z)
    if protocol == "extended":
        w *= b
    t, v = nodes(0, np.pi / 2, 96)
    v *= np.sin(t)
    return propagate(n, np.outer(b, np.sin(t)).ravel(), np.outer(w / w.sum(), v).ravel())


def measure(n, protocol):
    row, m = run(n, protocol)
    refined, rm = run(n, protocol, 1)
    tv = float(np.sum(abs(refined - 1 / n)) * 0.5)
    power = 2 / 3 if protocol == "critical" else (2 if n % 2 else 1)
    change = float(np.sum(abs(row - refined)))
    if max(m, rm, change) > 5e-9 or not 0 < tv < 1:
        raise ValueError((n, protocol, tv, m, rm, change))
    if n <= 64 and np.sum(abs(refined - direct(n, protocol))) > 1e-9:
        raise ValueError("independent quadrature disagrees")
    return n, protocol, tv, tv * n**power, max(m, rm), change


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--regenerate", action="store_true")
    p.add_argument("--all", action="store_true")
    args = p.parse_args()
    sizes = SIZES if (args.regenerate or args.all) else SIZES[:4]
    records = []
    for n in sizes:
        for protocol in ["critical", "extended"]:
            row = measure(n, protocol)
            print(*row, flush=True)
            records.append(row)
    if args.regenerate:
        with FILE.open("w", encoding="ascii", newline="") as f:
            csvout = csv.writer(f, lineterminator="\n")
            csvout.writerow(FIELDS)
            csvout.writerows(records)
    else:
        with FILE.open(encoding="ascii", newline="") as f:
            reader = csv.reader(f)
            if next(reader) != FIELDS:
                raise ValueError("header")
            rows = list(reader)
        if len(rows) != 2 * len(SIZES):
            raise ValueError("CSV length")
        for i, (n, p, t, y, m, r) in enumerate(records):
            expected = rows[i]
            if (
                [str(n), p] != expected[:2]
                or abs(float(expected[2]) - t) > 5e-10
                or abs(float(expected[3]) - y) > max(1.0e-5, t * n * n * 1.0e-7)
            ):
                raise ValueError((n, p, t, y, "data mismatch"))
        print("Independent quadrature and refinement checks passed.")


if __name__ == "__main__":
    main()
