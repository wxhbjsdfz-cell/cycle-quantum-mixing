"""Clock plots in Paper VI. Values are rounded for display only."""

import csv

import numpy as np
from contacts import certify, load_centres
from mesh import DATA, prefix, shifts
from plot_grid import INK, OCHRE, TEAL, plt, save, style
from scipy.optimize import brentq


def modes(t):
    gaps = 2 * np.sin(np.pi * np.arange(1, 4) / 7)
    y = np.asarray(t)
    return (1 + 2 * np.cos(np.multiply.outer(gaps[:, None] * gaps, y)).sum(axis=1)) / 7


def rounding(raw):
    case = certify(7, "first", [], raw[7])
    knots = [18, 19, 40, 41]
    w = prefix(7, 21, 0, 0, 40, knots, case["t"])
    x = np.arange(42)
    t = np.linspace(0, 41, 1100)
    a = 7 * np.array([0.467792, -0.827077, 1])
    f, (ax, b) = plt.subplots(
        1,
        2,
        figsize=(6.18, 2.35),
        layout="constrained",
        gridspec_kw={"width_ratios": [1.35, 1]},
    )
    ax.grid(axis="y")
    ax.axhline(0, color="#8195A0", lw=0.85, ls="--")
    ax.plot(t, a @ modes(t / 21), lw=1.1, color=INK)
    ax.scatter(x[:-1], a @ modes(x[:-1] / 21), color=TEAL, s=8, zorder=4)
    ax.scatter([41], a @ modes(41 / 21), color=OCHRE, marker="D", s=19, zorder=5)
    ax.set(
        xlabel=r"$21t$",
        ylabel=r"$10^{-6}\,L(t)$",
        xticks=[0, 10, 20, 30, 41],
        xlim=(-1, 42.5),
    )
    b.bar(range(4), list(map(float, w)), color=[TEAL, TEAL, TEAL, OCHRE], width=0.64)
    b.set(
        yscale="log",
        xticks=range(4),
        xticklabels=knots,
        xlabel=r"$j$",
        ylabel=r"$w_j$",
        ylim=(2.7e-5, 1),
    )
    b.grid(axis="y")
    save(f, "rounding")


def profile(case, m, phases):
    t, T = map(float, case["t"])
    q = (m + np.asarray(phases)) / t
    l, r = m / q, (m + 1) / q
    coef = np.cross(modes(l).T, modes(r).T)
    roots = []
    for a, b, w in zip(l, r, coef):
        time = brentq(lambda z, w=w: w @ modes(z), T - 0.002, T + 0.04, xtol=1e-15)
        M = modes([a, b, time])
        B = np.vstack([M, np.ones(3)])
        weights = np.linalg.lstsq(B, [0, 0, 0, 1], rcond=None)[0]
        if min(weights) < -1e-8 or max(abs(M @ weights)) > 1e-9:
            raise ArithmeticError("plot chord")
        roots.append(time)
    return q**2 * (np.array(roots) - T)


def overshoot(raw):
    case = certify(7, "first", [], raw[7])
    c = float(shifts(7, case)[0][0])
    x = np.linspace(0, 1, 121)
    f, (a, b) = plt.subplots(1, 2, figsize=(6.18, 2.55), layout="constrained")
    a.grid(axis="y")
    a.plot(x, c * x * (1 - x), lw=1.3, color=INK, label=r"$m\to\infty$")
    for m, col, ls in [(4, OCHRE, "--"), (25, TEAL, ":")]:
        a.plot(x, profile(case, m, x), color=col, lw=1.4, ls=ls, label=rf"$m={m}$")
    a.set(
        xlabel=r"$q t_1-m$",
        ylabel=r"$q^2(\tau-T_7)$",
        xlim=(0, 1),
        xticks=[0, 0.25, 0.50, 0.75, 1],
        yticks=[0, 0.1, 0.2, 0.3],
        ylim=(0, 0.328),
    )
    a.legend(
        frameon=False,
        fontsize=7,
        ncol=3,
        handlelength=1.6,
        loc="upper center",
        columnspacing=0.85,
    )
    with (DATA / "overshoot.csv").open(encoding="ascii") as stream:
        rows = list(csv.DictReader(stream))
    n = np.array([int(r["n"]) for r in rows])
    y = np.array([float(r["log_coefficient"]) for r in rows])
    for r, col, mark in [(1, OCHRE, "s"), (3, TEAL, "o")]:
        idx = (n % 4) == r
        b.scatter(n[idx], y[idx], s=8, color=col, marker=mark, label=rf"$4j+{r}$")
    b.set(
        xlim=(-4, 264),
        xlabel=r"$n$",
        ylabel=r"$C_n(0,0)$",
        xticks=[0, 64, 128, 192, 256],
        yticks=[0, 0.2, 0.4, 0.6],
    )
    b.grid(axis="y")
    b.legend(frameon=False, loc="lower right", fontsize=8)
    save(f, "overshoot")


if __name__ == "__main__":
    style()
    data = load_centres()
    rounding(data)
    overshoot(data)
