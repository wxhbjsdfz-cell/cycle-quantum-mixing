"""Verify and display the clock and weight examples of Paper V."""

import argparse

from contacts import DATA, certify, contacts, load_centres, require

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def clocks():
    out = {}
    for row in (DATA / "clocks.txt").read_text("ascii").splitlines():
        n, kind, *entries = row.split()
        n = int(n)
        k = n // 2 if kind != "equal" else 0
        require((n, kind) not in out, "repeated row")
        out[n, kind] = list(map(int, entries[:k])), list(map(int, entries[k:]))
    require(
        set(out) == {(n, kind) for n in PRIMES for kind in ("step", "shift", "equal")},
        "case list",
    )
    return out


def display(n, kind, indices, x, details=False):
    out = certify(n, kind, indices, x)
    if kind == "first":
        contacts(n, out)
        print("Positive and negative site classes:", out["plus"], out["minus"])
        print("Left error slope in magnitude:", out["rate"].str(20))
        print("Jitter coefficients:", out["kappa"].str(20), out["zeta"].str(20))
        print("Scaled difference from 1/(2T):", out["residual"].str(20))
    print(n, kind, "last time", out["t"][-1].str(20))
    if kind in {"step", "shift"}:
        print("  clock parameter", out["x"][0].str(20), "at", *indices)
    if details:
        print("     time, weight (enclosures)")
        for t, w in zip(out["t"], out["w"]):
            print("    ", t.str(24), w.str(24))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--first",
        type=int,
        choices=range(3, 258, 2),
        metavar="N",
        help="print the unique first law for this odd length 3 to 257",
    )
    p.add_argument(
        "--prime", type=int, choices=PRIMES, help="show all three clock examples"
    )
    args = p.parse_args()
    if args.first is not None:
        display(args.first, "first", [], load_centres()[args.first], True)
        return
    for (n, kind), (indices, x) in clocks().items():
        if args.prime in (None, n):
            display(n, kind, indices, x, args.prime is not None)
    if args.prime is None:
        print("Certified 30 regular clock examples.")


if __name__ == "__main__":
    main()
