"""Reproduce the three illustrations in Paper V from the certified data.

The plots use ordinary double precision for display. The interval tests
never consume values from this file or from the figures.
"""

import csv

import numpy as np
from contacts import DATA, certify, contacts, load_centres
from plot_grid import INK, OCHRE, TEAL, plt, save, style


def heptagon():
    n = 7
    out = certify(n, "first", [], load_centres()[n])
    contacts(n, out)
    a, b = map(float, out["t"])
    w = float(out["w"][0])
    c = np.array(list(map(float, out["dual"])))
    j = np.arange(7)
    p, q = (
        np.abs(np.fft.ifft(np.exp(2j * t * np.cos(2 * np.pi * j / 7)))) ** 2
        for t in (a, b)
    )
    np.testing.assert_allclose(w * p + (1 - w) * q, 1 / 7, atol=2e-15, rtol=0)
    f, (ax, g) = plt.subplots(1, 2, figsize=(6.18, 2.52), layout="constrained")
    ax.set(
        xlabel=r"$j$",
        ylabel=r"$w_i\,p_j(t_i)$",
        xticks=j,
        yticks=[0, 0.05, 0.1, 1 / 7],
        yticklabels=["0", "0.05", "0.10", "$1/7$"],
        ylim=(0, 0.18),
    )
    ax.grid(axis="y")
    ax.bar(j, w * p, color=TEAL, width=0.76, label=r"$t_1$")
    ax.bar(j, (1 - w) * q, bottom=w * p, color=OCHRE, width=0.76, label=r"$T_7$")
    ax.axhline(1 / 7, color=INK, lw=0.85, ls="--")
    ax.legend(ncol=2, frameon=False, loc="upper center", handlelength=1.25)
    t = np.linspace(0, b + 0.06, 700)
    u = 2 * np.sin(np.pi * np.arange(1, 4) / n)
    S = (1 + 2 * np.cos(np.outer(u, u)[:, :, None] * t).sum(axis=1)) / 7
    g.plot(t, c @ S, color=INK, lw=1.6)
    g.axhline(0, color="#8195A0", ls="--", lw=0.75)
    for x, color in zip([a, b], [TEAL, OCHRE]):
        g.scatter(x, 0, s=29, color=color, zorder=3)
    g.set(
        xlabel=r"$t$",
        ylabel=r"$c^{\mathsf{T}}S(t)$",
        xlim=(-0.035, 2.03),
        ylim=(-0.07, 0.57),
        xticks=[0, a, b],
        xticklabels=["0", r"$t_1$", r"$T_7$"],
        yticks=[0, 0.2, 0.4],
    )
    g.grid(axis="y")
    save(f, "heptagon")


def deadlines():
    with (DATA / "deadlines.csv").open(encoding="ascii") as stream:
        rows = list(csv.DictReader(stream))
    n = np.array([int(row["n"]) for row in rows])
    y = np.array([float(row["4T/n"]) for row in rows])
    z = np.log10([float(row["slope"]) for row in rows])
    f, (a, b) = plt.subplots(1, 2, figsize=(6.18, 2.48), layout="constrained")
    for ax in [a, b]:
        ax.set(xlim=(-3, 264), xlabel=r"$n$", xticks=[0, 64, 128, 192, 256])
        ax.grid(axis="y")
    a.axhline(1.2497955, color=INK, lw=0.8, ls="--")
    a.set(ylabel=r"$4T_n/n$", ylim=(0.89, 1.274), yticks=[0.9, 1, 1.1, 1.2, 1.25])
    b.set(ylabel=r"$\log_{10}\rho_n$", ylim=(-43, 2), yticks=[0, -10, -20, -30, -40])
    for r, color, marker in [(1, OCHRE, "s"), (3, TEAL, "o")]:
        m = n % 4 == r
        for ax, data in [(a, y), (b, z)]:
            ax.scatter(
                n[m], data[m], marker=marker, s=6, lw=0, c=color, label=f"$4j+{r}$"
            )
    a.legend(frameon=False, loc="lower right", handletextpad=0.18, markerscale=1.7)
    save(f, "deadlines")


def noise_costs():
    with (DATA / "jitter.csv").open(encoding="ascii") as stream:
        costs = list(csv.DictReader(stream))
    with (DATA / "deadlines.csv").open(encoding="ascii") as stream:
        times = {int(row["n"]): float(row["T"]) for row in csv.DictReader(stream)}
    n = np.array([int(row["n"]) for row in costs])
    t = np.array([times[j] for j in n])
    k = np.array([float(r["kappa"]) for r in costs])
    z = np.array([float(r["zeta"]) for r in costs])
    # The residual has a separate enclosure far below machine precision
    # relative to the summands. Do not reconstruct it from rounded numbers.
    r = np.array([float(a["residual"]) for a in costs])
    f, (a, b) = plt.subplots(1, 2, figsize=(6.18, 2.54), layout="constrained")
    for ax in [a, b]:
        ax.set(xlim=(-3, 264), xlabel=r"$n$", xticks=[0, 64, 128, 192, 256])
        ax.grid(axis="y")
    a.set(ylim=(0, 1.28), yticks=[0, 0.25, 0.50, 0.75, 1.0, 1.25])
    b.set(ylabel=r"$-\log|R_n|/n$", ylim=(0.38, 0.54), yticks=[0.4, 0.44, 0.48, 0.52])
    g = n % 4 == 1
    a.scatter(
        n[~g], 2 * t[~g] * k[~g], color=TEAL, s=8, lw=0, label=r"$2T_n\kappa_n,\ 4j+3$"
    )
    a.scatter(
        n[g],
        2 * t[g] * k[g],
        color=OCHRE,
        s=7,
        lw=0,
        marker="s",
        label=r"$2T_n\kappa_n,\ 4j+1$",
    )
    a.scatter(
        n[g],
        2 * t[g] * z[g],
        color=INK,
        s=11,
        lw=0,
        marker="^",
        label=r"$2T_n\zeta_n,\ 4j+1$",
    )
    a.legend(
        frameon=False,
        ncol=1,
        loc="lower right",
        labelspacing=0.1,
        borderpad=0.1,
        handletextpad=0.1,
        markerscale=1.5,
        fontsize=8,
    )
    for test, marker, color, label in [
        (r < 0, "s", OCHRE, r"$R_n<0$"),
        (r > 0, "o", TEAL, r"$R_n>0$"),
    ]:
        b.scatter(
            n[test],
            -np.log(abs(r[test])) / n[test],
            s=7,
            color=color,
            marker=marker,
            lw=0,
            label=label,
        )
    b.legend(frameon=False, loc="upper right", handletextpad=0.05, markerscale=1.6)
    save(f, "jitter")


if __name__ == "__main__":
    style()
    heptagon()
    deadlines()
    noise_costs()
