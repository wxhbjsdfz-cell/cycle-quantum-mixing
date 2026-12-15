"""Reproduce the proof checks. Run python3 verify.py --help for modes."""

import argparse
import os
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent


def run(module, *args):
    command = [sys.executable, "-u", module + ".py", *args]
    print("\n>>>", module, *args, flush=True)
    subprocess.run(command, cwd=BASE, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "mode",
        nargs="?",
        choices=["quick", "existence", "horizons", "extra", "limit", "even", "sparse", "mesh", "full"],
        default="quick",
        help="quick samples Papers I and II. Full includes the extra grid and Papers III–VI.",
    )
    args = parser.parse_args()
    for name in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"]:
        os.environ[name] = "1"
    if args.mode in {"quick", "existence", "full"}:
        for module in ("relations", "coefficients", "bounds"):
            run("code/" + module)
        run("code/check_orbits", *(["--quick"] if args.mode == "quick" else []))
    if args.mode in {"quick", "full"}:
        run("tests/second_orbits", *(["--quick"] if args.mode == "quick" else []))
    if args.mode in {"quick", "horizons", "full"}:
        for module in ("time_exact", "slit", "disk"):
            run("code/" + module)
        if args.mode == "quick":
            run("code/grid_check", "--case", "12")
            run("code/grid_check", "--half", "--case", "21")
            run("code/readout")
        else:
            run("code/grid_check")
            run("code/grid_check", "--half")
            run("code/readout", "--all")
        run("tests/checks", "-v")
    if args.mode in {"extra", "full"}:
        run("code/grid_check", "--extra")
    if args.mode in {"limit", "full"}:
        run("code/curved")
        run("code/periodic")
        run("tests/limit_checks", "-v")
        run("tests/strip_margins")
    if args.mode in {"even", "full"}:
        run("tests/even_checks", "-v")
    if args.mode in {"sparse", "full"}:
        run("code/velocities")
        run("code/clocks")
        run("code/contacts")
        run("tests/site_certificates")
        run("tests/sparse_checks", "-v")
    if args.mode in {"mesh", "full"}:
        run("code/mesh")
        run("tests/mesh_integer")
        run("tests/mesh_sites")
        run("tests/mesh_checks", "-v")
    print("\nCompleted", args.mode, "mode. Lean is a separate replay.", flush=True)


if __name__ == "__main__":
    main()
