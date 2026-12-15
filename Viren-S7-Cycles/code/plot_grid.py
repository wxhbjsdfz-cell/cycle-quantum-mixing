"""Plot the terminal indices in the independently verified integer certificates."""

import csv
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
INK = "#173453"
TEAL = "#027767"
OCHRE = "#B64D17"


def style():
    plt.rcParams.update(
        {
            "font.size": 9,
            "text.color": INK,
            "axes.labelcolor": INK,
            "axes.spines.right": False,
            "axes.spines.top": False,
            "axes.edgecolor": "#8195A0",
            "xtick.color": INK,
            "ytick.color": INK,
            "axes.linewidth": 0.65,
            "axes.axisbelow": True,
            "grid.color": "#DFE6EA",
            "grid.linewidth": 0.5,
            "pdf.fonttype": 42,
            "mathtext.fontset": "dejavusans",
        }
    )


def save(fig, name):
    OUT.mkdir(exist_ok=True)
    meta = {"Author": "Cycle Mixing Project", "Creator": "OpenAI Codex", "CreationDate": None}
    fig.savefig(OUT / (name + ".pdf"), metadata=meta)
    fig.savefig(OUT / (name + ".png"), dpi=360, metadata={"Software": "Cycle Mixing Project"})
    plt.close(fig)


def load():
    rows = []
    for row in (ROOT / "data/integer.txt").read_text().splitlines():
        n, *cols = map(int, row.split())
        rows.append((n, cols[n // 2], n // 2 + 1))
    with (ROOT / "data/horizons.csv").open("w", newline="") as fp:
        out = csv.writer(fp, lineterminator="\n")
        out.writerow(["n", "first_integer_horizon", "atoms"])
        out.writerows(rows)
    return np.array(rows).T


def main():
    style()
    n, t, _ = load()
    f, axes = plt.subplots(1, 2, figsize=(6.2, 2.67), layout="constrained")
    for ax in axes:
        ax.set(xlim=(0, 264), xlabel="$n$", xticks=[0, 64, 128, 192, 256])
        ax.grid(axis="y")
    left, right = axes
    left.set(ylim=(0, 282), ylabel=r"$T_{\mathbb{Z}}(n)$")
    left.yaxis.set_major_locator(MultipleLocator(64))
    right.set(ylim=(0.43, 1.28), ylabel=r"$T_{\mathbb{Z}}(n)/n$")
    right.yaxis.set_major_locator(MultipleLocator(0.2))
    left.plot(n, n // 2, lw=0.8, dashes=(2, 2), color="#7B8B9B")
    right.plot(n[n >= 24], (n[n >= 24] // 2) / n[n >= 24], lw=0.8, dashes=(2, 2), color="#7B8B9B")
    for k, c, mark, lab in ((0, OCHRE, "s", "$n=2k$"), (1, TEAL, "o", "$n=2k+1$")):
        g = n % 2 == k
        left.scatter(n[g], t[g], s=6, c=c, marker=mark, lw=0, label=lab)
        g = g & (n >= 24)
        right.scatter(n[g], t[g] / n[g], s=6, c=c, marker=mark, lw=0)
    left.legend(frameon=False, loc="upper left", handletextpad=0.3, markerscale=1.5)
    save(f, "integer")


if __name__ == "__main__":
    main()
