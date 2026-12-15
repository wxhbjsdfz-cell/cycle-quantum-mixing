"""Optional discovery code for Paper V. Does not modify the published tables.

Examples:
    python3 code/contact_search.py 31
    python3 code/contact_search.py 19 --kind shift
    python3 code/contact_search.py 31 --kind equal

The first command starts from short decimal guesses and uses earlier solutions
of the same parity class. The grid and equal-weight heuristics may vary with
floating-point software. The certificate checks are independent of discovery.
"""

import argparse
import math

import numpy as np
from clocks import PRIMES
from contacts import certify, contacts, dimension, response, system
from flint import arb, ctx
from scipy.optimize import linprog, root

SEEDS = {
    3: [0.7],
    5: [1.26, 0.2],
    7: [0.9, 1.905, 0.42],
    9: [1.47, 2.5, 0.07, 0.46],
    11: [0.975, 2.13, 3.14, 0.188, 0.456],
    13: [1.56, 2.73, 3.75, 0.035, 0.24, 0.436],
}


def predict(n, solutions):
    if n in SEEDS:
        return [arb(v) for v in SEEDS[n]]
    ctx.prec = 512
    k, s = dimension(n, "first")

    def extrapolate(count, times):
        result = []
        for i in range(count):
            # Align to the closer end, as the number of contacts increases by one.
            left = i < (count - 1) / 2
            degree = min(3, len(solutions), max(i, count - i - 1))
            values = []
            for j in range(1, degree + 1):
                x = solutions[-j]
                b = s - j
                row = x[:b] if times else x[b:] + [1 - sum(x[b:])]
                v = row[i if left else i - j]
                values.append(v if times else v.log())
            z = sum(
                (-1) ** (j + 1) * math.comb(degree, j) * x
                for j, x in enumerate(values, 1)
            )
            result.append(z if times else z.exp())
        return result

    w = extrapolate(k, False)
    return extrapolate(s, True) + [u / sum(w) for u in w[:-1]]


def refine(n, kind, indices, guess):
    x = guess
    for bits in (n + 115, 6 * n + 240):
        ctx.prec = bits
        ev = response(n)
        for _ in range(14):
            f, J = system(n, kind, indices, x, ev)
            dx = J.solve(f).entries()
            x = [(a - b).mid() for a, b in zip(x, dx)]
            if max(abs(v.mid()) for v in dx) < arb(2) ** (-(2 * bits // 5)):
                break
        else:
            raise ArithmeticError("try another seed")
    return x


def dyadic(n, x):
    return [int((v * (1 << (4 * n + 144))).floor().unique_fmpz()) for v in x]


def discover_first(last):
    previous = []
    for n in range(3 if last % 4 == 3 else 5, last + 1, 4):
        # 15 can use lengths 11 and 7. Exclude 3 as there is only one node.
        previous_x = previous[-min(3, (n - 5) // 4) :]
        x = refine(n, "first", [], predict(n, previous_x))
        row = dyadic(n, x)
        out = certify(n, "first", [], row)
        contacts(n, out)
        print("verified", n, out["t"][-1].str(19), flush=True)
        previous.append(x)
    print(last, *row)


def approximate(n, kind):
    h = n // 2
    s = np.sin(np.pi * np.arange(1, h + 1) / n)
    G = 4 * np.outer(s, s)

    def value(t):
        return ((1 + 2 * np.cos(t[:, None, None] * G).sum(axis=2)) / n).T

    def derivative(t):
        return (-2 / n * (np.sin(t[:, None, None] * G) * G).sum(axis=2)).T

    if kind == "equal":
        rng = np.random.default_rng(1949 + n)
        best = None
        for i in range(250 + 15 * n):
            y = (
                rng.random(h)
                if i > 40
                else np.sort(np.sqrt(1 - ((np.arange(h) + 0.5) / h) ** 2))
            )
            x = y * (n * 0.4 + rng.random() * n * 0.75)

            def eq(t):
                return value(t).mean(axis=1), derivative(t) / h

            sol = root(
                eq, x, jac=True, tol=1e-12, options={"maxfev": 120, "factor": 0.45}
            )
            a = np.sort(abs(sol.x))
            if (
                max(abs(sol.fun)) < 1e-11
                and (h == 1 or np.min(np.diff(a)) > 1e-5)
                and (best is None or a[-1] < best[-1])
            ):
                best = a
        if best is None:
            raise ArithmeticError("no equal-weight seed")
        return [], best

    def solve(u, z):
        w = np.r_[z[1:], 1 - sum(z[1:])]
        t = u * z[0] if kind == "step" else u + z[0]
        P = value(t)
        J = derivative(t)
        return P @ w, np.column_stack(
            [J @ (w * u if kind == "step" else w), P[:, :-1] - P[:, [-1]]]
        )

    for factor in (2, 4, 8):
        idx = np.arange(int(kind == "step"), factor * n + 1)
        choices = (
            [1.0, 0.95, 1.1, 0.89, 1.51]
            if kind == "step"
            else [0.125, 0.4, 0.7, 0.94, 0.01]
        )
        for a in choices:
            t = a * idx if kind == "step" else idx + a
            lp = linprog(
                idx.astype(float),
                A_eq=np.vstack([value(t), np.ones(len(idx))]),
                b_eq=[0] * h + [1],
            )
            if not lp.success:
                continue
            ids = np.where(lp.x > 1e-8)[0]
            if len(ids) != h + 1:
                continue
            # Move the clock to the boundary of the current simplex.
            for j in ids[np.argsort(lp.x[ids])]:
                kept = ids[ids != j]
                u = idx[kept]
                sol = root(
                    lambda z, u=u: solve(u, z),
                    np.r_[a, lp.x[kept[:-1]]],
                    jac=True,
                    tol=1e-12,
                )
                if (
                    max(abs(sol.fun)) > 1e-12
                    or sol.x[0] <= 0
                    or kind == "shift"
                    and sol.x[0] >= 1
                ):
                    continue
                if min(np.r_[sol.x[1:], 1.0 - sum(sol.x[1:])]) > 1e-7:
                    return u.tolist(), sol.x
    raise ArithmeticError("no clock seed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument(
        "--kind", choices=("first", "step", "shift", "equal"), default="first"
    )
    args = p.parse_args()
    n, kind = args.n, args.kind
    if kind == "first":
        if n not in range(3, 258, 2):
            p.error("choose an odd length from 3 through 257")
        discover_first(n)
    else:
        if n not in PRIMES:
            p.error("choose an odd prime below 32")
        j, raw = approximate(n, kind)
        x = refine(n, kind, j, [arb(float(v)) for v in raw])
        row = dyadic(n, x)
        certify(n, kind, j, row)
        print(n, kind, *j, *row)


if __name__ == "__main__":
    main()
