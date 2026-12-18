# Reproduce the fifth-trace checks

[Overview](README.md) · [Paper](Fifth-trace.pdf) · [Expected output](logs)

Work from the repository root. Use Python 3.10 or later with assertions enabled. The Python checks use only the standard library. The recorded run used Python 3.12, GCC 14.2 and Lean 4.19.0 on x86-64 Linux. The large order sweep can need about a gigabyte of memory.

## 1. Start with an actual group

```sh
python3 -B check.py --hashes
```

This checks all distributed files against `SHA256SUMS`, then prints the table below. Omit `--hashes` if you are editing files. Checksums verify file integrity only.

```text
Group   order     M    T1    T2    T3    T4    T5
C(16)      16   256    16    32    16    64    16
D(5,2)     40   256    16    32    16    64    56
I(1)      120    74    10    18    16    22    30
```

The group tables are constructed in [group_tables.py](src/group_tables.py). The last group is $\mathrm{SL}(2,\mathbb{F}_5)$. [Direct enumeration](src/twist_orbits.py) lists commuting pairs, quotients by simultaneous conjugation and counts cycles. A second count uses triples satisfying the presentation on page 2. A [centralizer computation](src/twist_tables.py) gives a third comparison. The quick example checks the complete traces up to the order of each group and the seven cycle counts for the Poincaré sphere. It uses no row formula to produce the displayed numbers.

**Parameter order matters.** The paper and printed example use D(n,m). Python row functions take `('D', m, n)`. The C++ table uses the mathematical order described at the top of its source.

## 2. Run the searches

```sh
python3 -B check.py --full
python3 -B check.py --cpp
```

The first command runs 14 experiments and compares their output with the recorded logs, ignoring surrounding whitespace. [check.py](check.py) lists the exact arguments. The second requires a C++17 compiler named `c++` or set in `CXX`. It compiles in a temporary directory and compares every line with [twist_pairs.tsv](logs/twist_pairs.tsv). The flags can be combined.

| Programs in [src](src) | What they test |
| --- | --- |
| `twist_orbits`, `twist_tables` | Explicit examples in all five families, including linked actions and the odd-dihedral counterexample. |
| `twist_rows`, `twist_adapt`, `twist_checks` | The row formulas, 251,578 rows through order 100,000, adaptive normalized readings, ties and counterexamples. |
| `twist_universal`, `twist_rule`, `twist_powers` | The finite-list criterion and a separate quadratic search for powers through 10,000. |
| `twist_periods`, `twist_extra_pair` | A group-order sweep through one million with 109,852 pairs of equal state count, and a direct example for power 125,860. |
| `twist_density`, `twist_density_check`, `twist_direct.cpp` | Two finite calculations give the same 160 reduced pairs and 112 minimal bases for the chosen range. The tail bound in Appendix E is a written proof. |
| `twist_runs`, `twist_patterns` | Finite checks of runs, sample words and templates. The entropy results require additional arguments. |

The number **174,834** counts powers through one million judged sufficient by the proposed criterion. The order sweep and the power sweep put bounds on different variables. Neither finite computation proves the universal assertion.

To see a failure of recovery and then try to repair it, run the following.

```sh
python3 -B - <<'PY'
import sys
sys.path.insert(0, "src")
from twist_rule import ambiguity
for powers in ([4], [40], [4, 40], [5]):
    print(powers, ambiguity(powers))
PY
```

The first two queries each give two rows with identical counts. The last two return `None` under the criterion in Appendix D. Each query includes the state count. Check the reduction of common factors and the exceptional equality in (10) before relying on the criterion.

## 3. Rebuild the arithmetic proofs

The [toolchain](lean-toolchain) pins Lean 4.19.0. The [Lake manifest](lake-manifest.json) pins [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its dependencies. With [elan](https://github.com/leanprover/elan) and Git installed, use the commands below. The first command may download several gigabytes of dependencies and caches.

```sh
lake exe cache get
lake env python3 -B src/verify_lean.py --replay
lake env python3 -B src/check_refutations.py
```

For an editor build use `lake build`. The verification scripts instead build fresh project objects in temporary directories. If you already have a compatible Mathlib checkout with cached dependencies, set `ROOT=$PWD` here, change to that checkout, then run `lake env python3 -B "$ROOT/src/verify_lean.py" --replay` and `lake env python3 -B "$ROOT/src/check_refutations.py"`. With the correct `lean` on `PATH` and the matching compiled dependencies on `LEAN_PATH`, the two scripts also run directly without `lake env`.

| Source | Formal statement |
| --- | --- |
| [TwistRatios](lean/TwistRatios.lean#L72) | Arithmetic comparison for the infinite dihedral family. |
| [TwistDecoder](lean/TwistDecoder.lean#L153-L171) | Equality of the two explicit formulas forces equality of shape and parameters. `sharp_five` evaluates the example state and fifth-trace values. The agreement at powers one through four is checked separately by direct enumeration. |
| [TwistFirst](lean/TwistFirst.lean#L85-L130) | First-trace ties, a sufficient cyclicity bit and the equality table for the exceptional pair. |

The [recorded replay](logs/focus_replay.txt) checks the axiom reports of 21 named theorems. It allows only `propext`, `Classical.choice` and `Quot.sound`. Relative kernel replay covers 187 new safe declarations, including 129 theorems counting generated declarations. It skips 138 implementation artifacts and trusts the external imports. The last lines in the log come from the optional second checker below.

The [negative controls](logs/refutations.log) first accept four true statements, then require rejection of four deliberately altered values. One catches an earlier error. For odd dihedral index the central involution exchanges two transverse classes. Treating them as fixed gives 8 instead of 6 at the first power for D(3,1). Another failed guess was cutoff eleven. The order-16 and order-40 groups both give 16 at power eleven.

**Scope.** The proofs start with the explicit row expressions. The classification of free spherical actions, derivation of (3), interpretation of the parity bit using curl, normalized stability results, list criterion, density and entropy all require separate mathematical review.

### Optional second checker

Use [Lean4Lean at c0273e3](https://github.com/digama0/lean4lean/tree/c0273e3c2de46a7de695fca618376a5b9aa84489). From the root of this repository start with `ROOT=$PWD`. In a clean checkout of that revision, run the following.

```sh
git apply "$ROOT/audit/Lean4Lean-fuel.patch"
lake build lean4lean
export L4L="$PWD/.lake/build/bin/lean4lean"
cd "$ROOT"
lake env python3 -B src/verify_lean.py --replay --l4l
```

The [patch](audit/Lean4Lean-fuel.patch) raises four iteration limits from 1,000 to 5,000,000. A larger process stack may be needed. This run trusts each module’s imports. Lean4Lean is derived from the Lean kernel implementation, so the two can share bugs.

## 4. Build the PDFs

Use a TeX Live installation with pdfLaTeX, Latin Modern, Helvetica, TikZ, titlesec, lastpage, needspace and the packages in [format.tex](paper/format.tex).

```sh
cd paper
for document in Brief Twist
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$document.tex"
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$document.tex"
done
```

The outputs are `paper/Brief.pdf` and `paper/Twist.pdf`. The distributed copies are [Brief.pdf](Brief.pdf) and [Fifth-trace.pdf](Fifth-trace.pdf). Different TeX versions can produce different PDF hashes. The root manifest covers the distributed files only.
