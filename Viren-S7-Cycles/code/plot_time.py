"""Evaluate the independent asymptotic formulas and draw a protocol comparison.

Only for illustration. The quadratures here are floating point.
"""

import csv

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import MaxNLocator
from plot_grid import INK, OCHRE, ROOT, TEAL, save, style
from readout import bump, density, nodes


def constants(order=192, count=4096):
    """Even Fourier l1 norm by FFT, odd curvature integral by the inflection points."""
    t, w = nodes(-1, 1, order)
    norm = w @ bump(t)
    x = 3 ** (-1 / 4)
    deriv = (2 * x / (1 - x * x) ** 2) * bump(x) / norm
    odd = 4 * deriv / (0.25**2 * 12)
    u = np.arange(count) / count
    wave = np.sin(np.pi * u)
    use = wave > 0.8
    r = 1 / wave[use]
    freq = np.zeros(count)
    freq[use] = density(r, 0.75, 1.25, "extended", order) * r
    even = np.sum(abs(np.fft.rfft(freq, norm="forward")) * np.r_[1, 2 * np.ones(count // 2 - 1), 1])
    return np.array([even, odd])


def read():
    with (ROOT / "data/protocols.csv").open(encoding="ascii", newline="") as f:
        return list(csv.DictReader(f))


def panel(ax, rows, protocol, scale):
    for parity, col, symbol, label in [(0, OCHRE, "s", r"$n=2^j$"), (1, TEAL, "o", r"$n=2^j-1$")]:
        pairs = [
            (int(r["n"]), float(r["scaled_tv"]) / scale[parity])
            for r in rows
            if r["protocol"] == protocol and int(r["n"]) % 2 == parity
        ]
        n, val = np.array(pairs).T
        ax.plot(
            n,
            val,
            marker=symbol,
            color=col,
            ms=4.3,
            lw=1.1,
            markeredgewidth=0.55,
            markeredgecolor="white",
            label=label,
        )
    ax.set_xscale("log", base=2)
    ax.set(
        xticks=[32, 128, 512, 2048, 4096],
        xticklabels=["32", "128", "512", "2048", "4096"],
        xlabel=r"$n$",
        xlim=(26, 5680),
    )
    ax.yaxis.set_major_locator(MaxNLocator(5))
    ax.grid(axis="y")
    ax.tick_params(axis="x", labelsize=8)


def main():
    const = constants()
    refined = constants(256, 8192)
    print("Even coefficient, odd coefficient", *refined)
    if max(abs(refined - const)) > 1e-7:
        raise ValueError("constant refinement")
    style()
    rows = read()
    f, (a, b) = plt.subplots(1, 2, figsize=(6.26, 2.69), layout="constrained")
    panel(a, rows, "critical", [1, 1])
    panel(b, rows, "extended", refined)
    a.set(ylim=(1.45, 2.10), ylabel=r"$n^{2/3}\,e_n$", title=r"$A=1$")
    b.set(ylim=(0.775, 1.19), ylabel=r"$e_n\,/\,e_n^{\rm lead}$", title=r"$A=1.25$")
    b.axhline(1, lw=0.95, color=INK, dashes=(3, 3), zorder=0)
    a.legend(frameon=False, loc="lower right", fontsize=8, handlelength=1.5, handletextpad=0.5)
    save(f, "protocols")


if __name__ == "__main__":
    main()
