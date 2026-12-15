"""Rebuild the offline Chinese reader or check the distributed copy.

The reader illustrates certified results with ordinary floating point.
Neither the illustration nor the tests here certify any theorem.
"""

import argparse
import csv
import json
import math
import re
from fractions import Fraction
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
TEMPLATE = ROOT / "code" / "reader.html.in"
OUTPUT = ROOT / "reader.html"
PAPERS = (
    (
        "I",
        "paper",
        "每个简单环都可以精确均匀",
        "存在性、代数时刻的最少点数与笛卡尔积",
        "§ 1–3",
    ),
    (
        "II",
        "time",
        "截止时间与最小误差",
        "临界时间尺度、总变差与六环首个最优分布",
        "§ 1、9",
    ),
    ("III", "limit", "奇环的变分极限", "极限常数、势论刻画与上下界", "§ 1、6–8"),
    ("IV", "even", "偶环所需时间的下界", "为什么线性增长的截止时间最终不够", "§ 1–2"),
    (
        "V",
        "sparse",
        "稀疏观测与最早分布",
        "素数环可调参数、128 组截止时间与抖动",
        "§ 2、7–9",
    ),
    (
        "VI",
        "mesh",
        "观测时钟与取整",
        "七环反例、加密计数与大环上的覆盖条件",
        "§ 2–5、7",
    ),
)


def require(ok, diagnostic):
    if not ok:
        raise ValueError(diagnostic)


def read_table(name):
    with (DATA / name).open(encoding="ascii") as f:
        rows = list(csv.DictReader(f))
    result = {int(d["n"]): d for d in rows}
    require(len(result) == len(rows), "duplicate row in " + name)
    return result


def continuous_law(n, x):
    """Decode the dyadic center. Form the last weight before rounding."""
    h = n // 2
    k = h // 2 + 1
    s = h + 1 - k
    q = 2 ** (4 * n + 144)
    require(len(x) == h, "center length")
    times = [0] * (k - s) + x[:s]
    weights = x[s:] + [q - sum(x[s:])]
    require(times == sorted(set(times)) and min(times) >= 0, "nodes")
    require(len(weights) == k and min(weights) > 0, "weights")
    return [
        [float(Fraction(t, q)), float(Fraction(w, q))] for t, w in zip(times, weights)
    ]


def clocks():
    deadlines = read_table("deadlines.csv")
    integer = {
        n: int(v["first_integer_horizon"])
        for n, v in read_table("horizons.csv").items()
    }
    require(set(integer) == set(range(3, 257)) - {4}, "integer range")
    half = {}
    for name in ("half.txt", "half-extra.txt"):
        for line in (DATA / name).read_text("ascii").splitlines():
            n, *d = map(int, line.split())
            require(n not in half and n % 2 and len(d) == n, "half-step row")
            require(d[n // 2] == (5 * n + 4) // 8, "half-step index")
            half[n] = d[n // 2] / 2
    require(len(half) == 153, "half-step count")
    rows = {}
    for file in sorted(DATA.glob("odd-*.txt")):
        for line in file.read_text("ascii").splitlines():
            n, *x = map(int, line.split())
            vals = continuous_law(n, x)
            require(n not in rows and len(vals) == int(deadlines[n]["atoms"]), "law")
            t = vals[-1][0]
            require(abs(t - float(deadlines[n]["T"])) < 1e-11, "deadline")
            require(t <= half[n] <= integer.get(n, math.inf), "clock ordering")
            rows[n] = {"times": vals, "half": half[n], "integer": integer.get(n)}
    require(sorted(rows) == list(range(3, 258, 2)), "odd range")
    return rows, integer


def tick_weights():
    # These decimal midpoints belong to the 1/21 example of Paper VI.
    hit = [
        s
        for s in (DATA / "replay.txt").read_text("utf-8").splitlines()
        if s.startswith("Weights at 18 19 40 41 :")
    ]
    require(len(hit) == 1, "seven-cycle record")
    w = [float(x) for x in re.findall(r"\[([0-9.eE+-]+) \+/-", hit[0])]
    require(len(w) == 4 and min(w) > 0 and abs(math.fsum(w) - 1) < 1e-14, "tick law")
    return w


def render(rows, integer, masses):
    links = "\n".join(
        f'<li><span class="index">{number}</span><div><b>{title}</b>'
        f'<small>{subtitle} · {sections}</small></div><div class="booklinks">'
        f'<a href="./paper/{stem}-zh.pdf">中文</a><a href="./paper/{stem}.pdf">EN</a></div></li>'
        for number, stem, title, subtitle, sections in PAPERS
    )
    text = TEMPLATE.read_text("utf-8")
    for name, obj in [
        ("DATA", rows),
        ("INT", integer),
        ("MASS", masses),
        ("PAPERS", links),
    ]:
        key = "@" + name + "@"
        require(text.count(key) == 1, key)
        value = (
            obj
            if isinstance(obj, str)
            else json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
        )
        text = text.replace(key, value)
    return text


class ReaderLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = []
        self.links = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        require("src" not in a, "reader loads an external resource")
        if "id" in a:
            self.ids.append(a["id"])
        if tag == "a":
            self.links.append(a["href"])

    def check(self, text):
        self.feed(text)
        self.close()
        require(len(set(self.ids)) == len(self.ids), "duplicate id")
        for url in self.links:
            if url.startswith("#"):
                require(url[1:] in self.ids, url)
            elif not url.startswith("https://"):
                target = (ROOT / url).resolve()
                require(target.is_relative_to(ROOT) and target.is_file(), url)
        require(sum(url.endswith(".pdf") for url in self.links) == 12, "paper links")


def check_probabilities(rows, masses):
    """Use a complex inverse FFT, independent of the browser's cosine expansion."""
    import numpy as np

    def sites(n, times):
        lam = 2 * np.cos(2 * np.pi * np.arange(n) / n)
        return abs(np.fft.ifft(np.exp(1j * np.outer(times, lam)))) ** 2

    deviations = []
    for n, row in rows.items():
        t, w = np.asarray(row["times"]).T
        deviations.append(max(abs(w @ sites(n, t) - 1 / n)))
    require(max(deviations) < 2e-13, "position diagnostic")
    p = sites(7, np.arange(42) / 21)
    beta = 7 * p @ np.cos(2 * np.pi * np.outer(np.arange(7), [1, 2, 3]) / 7)
    test = beta @ [467792, -827077, 1000000]
    require(min(test[:-1]) >= 37 and test[-1] < 0, "test function diagnostic")
    require(max(abs(masses @ p[[18, 19, 40, 41]] - 1 / 7)) < 2e-13, "grid diagnostic")
    print("Floating point diagnostics passed for 128 laws and the seven-cycle grid.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="compare bytes and run NumPy diagnostics"
    )
    args = parser.parse_args()
    rows, indices = clocks()
    weights = tick_weights()
    html = render(rows, indices, weights)
    ReaderLinks().check(html)
    if args.check:
        require(OUTPUT.read_bytes() == html.encode("utf-8"), "reader differs")
        check_probabilities(rows, weights)
        print("Reader matches the template and data. Local links passed.")
    else:
        OUTPUT.write_bytes(html.encode("utf-8"))
        print("Wrote reader.html")


if __name__ == "__main__":
    main()
