#!/usr/bin/env python3
"""Reproduce the examples. With --full, run all Python experiments in Note 41."""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
LOG = ROOT / "logs"
sys.path.insert(0, str(SRC))


def examples():
    from group_tables import cyclic, linked_dihedral, sl25
    from twist_orbits import from_pairs
    from twist_tables import torus

    groups = [
        ("C(16)", cyclic(16), [256, 16, 32, 16, 64, 16]),
        ("D(5,2)", linked_dihedral(5, 2), [256, 16, 32, 16, 64, 56]),
        ("I(1)", sl25(), [74, 10, 18, 16, 22, 30]),
    ]
    print("Group   order     M    T1    T2    T3    T4    T5")
    for label, group, expected in groups:
        _, _, traces = from_pairs(group)
        assert traces[:6] == expected, (label, traces[:6])
        cycles = torus(group)
        assert all(t == sum(j*c for j, c in cycles.items() if q % j == 0)
                   for q, t in enumerate(traces)), label
        if label == "I(1)":
            assert dict(cycles) == {1: 10, 2: 4, 3: 2, 4: 1, 5: 4, 6: 1, 10: 2}
        print(f"{label:<8}{len(group):5}" + "".join(f"{x:6}" for x in traces[:6]))
    print("PASS  Counts from explicit multiplication and conjugation")


def check_hashes():
    entries = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for line in entries:
        digest, name = line.split("  ", 1)
        f = (ROOT / name).resolve()
        assert ROOT in f.parents and f.is_file(), name
        assert hashlib.sha256(f.read_bytes()).hexdigest() == digest, name
    print("PASS  SHA-256 for", len(entries), "distributed files")


def full():
    tests = [
        "twist_orbits", "twist_tables", "twist_rows", "twist_adapt",
        "twist_checks", "twist_universal", "twist_rule 1000000",
        "twist_powers 10000", "twist_periods 1000000", "twist_extra_pair",
        "twist_density 15 26 12 --verbose", "twist_density_check",
        "twist_runs", "twist_patterns",
    ]
    for line in tests:
        script, *params = line.split()
        cmd = [sys.executable, "-B", str(SRC / (script + ".py")), *params]
        result = subprocess.run(cmd, check=True, cwd=ROOT, capture_output=False,
                                stdout=subprocess.PIPE, text=True)
        recorded = (LOG / (script + ".log")).read_text(encoding="utf-8")
        if result.stdout.strip() != recorded.strip():
            import difflib
            delta = difflib.unified_diff(recorded.splitlines(True), result.stdout.splitlines(True),
                                         fromfile="recorded", tofile="observed")
            raise RuntimeError(script + " output changed\n" + "".join(delta)[:2400])
        print("PASS ", line, flush=True)


def cpp():
    compiler = os.environ.get("CXX", "c++")
    with tempfile.TemporaryDirectory(prefix="fifth-trace-") as td:
        exe = Path(td) / "direct"
        subprocess.run([compiler, "-O3", "-std=c++17", str(SRC / "twist_direct.cpp"),
                        "-o", str(exe)], check=True)
        result = subprocess.run([str(exe)], check=True, stdout=subprocess.PIPE, text=True)
        assert result.stdout == (LOG / "twist_pairs.tsv").read_text(encoding="utf-8")
    print("PASS  Independent C++ enumeration reproduced the entire pair table")


def main():
    if not __debug__:
        sys.exit("Leave Python assertions enabled. Run without -O.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="also run 14 recorded experiments")
    p.add_argument("--cpp", action="store_true", help="also compile and run the independent C++17 enumeration")
    p.add_argument("--hashes", action="store_true", help="also verify the distribution manifest")
    args = p.parse_args()
    if args.hashes:
        check_hashes()
    examples()
    if args.cpp:
        cpp()
    if args.full:
        full()


if __name__ == "__main__":
    main()
