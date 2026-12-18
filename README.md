# The fifth trace and the Poincaré sphere

[One-page brief](Brief.pdf) · [Research paper, 40 pages](Fifth-trace.pdf) · [Reproduce the results](REPRODUCE.md) · [Lean statements](lean/TwistDecoder.lean#L153-L171)

**Can two numbers identify a spherical three-manifold?** Two groups of orders 16 and 40 have the same number of states and give the same answers after one, two, three and four twists. After five twists, their answers are **16 and 56**. The draft argues that no two distinct rows can agree that long.

## The question

Fix a round scale and allow orientation reversal. Let $G$ be the deck group of a closed round spherical three-manifold. A state $[x,y]$ is an ordered commuting pair in $G$ up to simultaneous conjugation. The torus twist sends $[x,y]$ to $[x,xy]$. Count the states ($M$), then count how many return after $q$ twists ($\tau_q$).

**Claim for review.** The pair $(M,\tau_5)$ identifies every noncyclic quotient up to isometry. In the cyclic case it determines only the order. At order $p$, every lens-space slope gives $M=p^2$ and $\tau_q=p\gcd(p,q)$, even if all powers are available.

| Deck group | Order | M | τ₁ | τ₂ | τ₃ | τ₄ | **τ₅** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Cyclic | 16 | 256 | 16 | 32 | 16 | 64 | **16** |
| Linked dihedral D(5,2) | 40 | 256 | 16 | 32 | 16 | 64 | **56** |
| Binary icosahedral, Poincaré sphere | 120 | 74 | 10 | 18 | 16 | 22 | **30** |

The first two rows rule out every smaller cutoff even when all preceding traces are available. The Poincaré sphere itself is easier. Its known count of 74 already identifies it in this class. Ten fixed states and four cycles of length five give its fifth trace of 30.

This is a **finite group invariant**. Recovering these two numbers from an ordinary Laplace or curl spectrum remains a separate question. No observational claim about the universe is made.

## Try it

Run from the repository root with Python 3.10 or later. The quick example uses only the standard library.

```sh
python3 -B check.py
```

This reconstructs the table from multiplication in three groups, enumerates conjugacy orbits, follows the twist cycles and checks a second count using triples. [Full instructions](REPRODUCE.md) cover the larger searches, negative controls, Lean 4.19 replay, C++ enumeration and paper sources.

## Where independent review matters

| Check | Location | Evidence and limits |
| --- | --- | --- |
| Do the five rows cover every free action and identify its isometry class at the stated scale? | Paper pp. 4–6, [explicit group constructions](src/group_tables.py) | Written use of the classification, with finite tests. Check the linked dihedral and tetrahedral cases. |
| Are the state and trace formulas correct? | Equation (3), [direct orbits](src/twist_orbits.py), [centralizers](src/twist_tables.py) | The general derivation is on paper. The examples include a regression test for an incorrect odd-dihedral count. |
| Do the two formulas recover the parameters? | Paper pp. 7–9, [Lean theorem](lean/TwistDecoder.lean#L153-L166) | Lean checks this arithmetic implication for all positive scales and dihedral indices at least two. |
| What information is missing after one twist? | Appendix A, [first-trace theorem](lean/TwistFirst.lean#L85-L118) | Lean checks the only possible tie and the sufficiency of a cyclic/noncyclic flag. Its realization by curl parity is a written argument. |
| What if we vary the powers or take fractions? | Paper pp. 10–15 and Appendices B–E, [tests](logs) | The stability estimates, general list criterion, density and entropy arguments need independent review. |

A useful counterexample would give a group presentation or a free action, the row and parameters, and either a direct count disagreeing with (3) or two inequivalent rows with identical $(M,\tau_5)$. A citation establishing the same cutoff would be just as welcome. Please include the theorem or page number when reporting a reference.

## Prior work and disclosure

The torus action and its relation to finite group doubles are established. See [Fjelstad and Fuchs](https://arxiv.org/abs/1506.03263), [Coquereaux and Zuber, §4.1](https://arxiv.org/abs/1212.4879) and [Kaur, Prajapati and Prasad](https://arxiv.org/abs/1905.07957). The geometric input draws on [Scott](https://doi.org/10.1112/blms/15.5.401) and [Mecchia and Seppi](https://arxiv.org/abs/1607.06281). The question for prior-art review is the **two-count recovery theorem and its sharp cutoff** across the spherical families, including linked actions.

Michael Jorgensen research project · 18 December 2026 · Draft for independent review. ChatGPT and Codex assisted with conjectures, arguments, software, formalization and writing. The work has not been peer reviewed. Priority is unresolved. “Note 41” in the source files refers to [this paper](Fifth-trace.pdf).
