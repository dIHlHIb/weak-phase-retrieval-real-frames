# How many real measurements does weak phase retrieval need?

*Written and checked with heavy use of AI systems. An AI reader separate from the author reviewed it and rewrote parts. No human expert or journal has reviewed it.*

**Seven in dimension four, and $2n-1$ in every dimension $n\ge4$.**
The minimum numbers of rows in a real frame are

| Dimension | 1 | 2 | 3 | 4 | 5 | $n\ge6$ |
|---|---:|---:|---:|---:|---:|---:|
| Weak phase retrieval | 1 | 2 | 4 | 7 | 9 | $2n-1$ |
| Ordinary phase retrieval | 1 | 3 | 5 | 7 | 9 | $2n-1$ |

A measurement returns $|f_i^T x|$. When two real signals give identical
data, weak retrieval asks for one sign relating their coordinate signs
**where both entries are nonzero**. Equivalently the numbers $x_jy_j$
are all nonnegative or all nonpositive. The coordinates are fixed.
A frame must span. If empty families are allowed without spanning,
the first weak minimum becomes **0**. See [the source wording](SOURCES.md).

This answers [Problem 9.2 of Casazza et al.](https://arxiv.org/pdf/2110.06868#page=15)
negatively in every requested dimension. The earlier public
[Part 1 of *Three limits in finite phase retrieval*](https://github.com/dIHlHIb/phase-retrieval-limits#real-frames)
already excludes $2n-2$ for $n\ge9$.
The extension covers dimensions 4–8.

## A check on the six-row example

Botelho-Andrade, Casazza, Ghoreishi, Jose and Tremain,
[*Weak Phase Retrieval*](https://doi.org/10.1007/978-3-319-69802-1_7),
give an important lower bound and a four-row example in dimension three.
The following check concerns the six rows displayed in
[§5, p. 12 of the public manuscript](https://arxiv.org/pdf/1612.08018#page=12),
in their order. Each sign denotes a unit entry.

```text
 + + + -
 - + + +
 + - + +
 + + - -
 + - + -
 + - - +
```

Take $x=(2,2,0,1)$ and $y=(1,1,0,-1)$. Both lists of magnitudes are
$(3,1,1,3,1,1)$. The products are $(2,2,0,-1)$. In particular positions
one and four require opposite global choices. Thus these rows fail
weak retrieval. [The calculation](BOUNDARY.md) explains why the shared
zero matters and identifies a missing term. The impossibility proof
covers every other choice of six real rows as well.

## Proof and limits

[PROOF.md](PROOF.md) gives the proof. At $2n-2$ rows every complementary
pair of normals must agree in absolute coordinates after scaling. In
dimension four this would force five independent quadratics in a space
of dimension four. In higher dimensions the proof uses six vertices,
a [local algebraic argument](THREE.md) and an [integer enumeration](local_check.py).
[BOUNDARY.md](BOUNDARY.md) also gives an algebraic check of all four-row
families in dimension three.

**Formal coverage.** Lean checks the full minimum through dimension
four for arbitrary families, the general $2n-2$ lower and $2n-1$
upper bounds for $n\ge2$, the equivalence with complementary normals,
the coordinate-plane obstruction, and the displayed counterexample
over the reals. The sharp lower bound for $n\ge5$ here relies on the
written geometry and finite enumeration. Lean checks several scalar
identities in that argument. There is no end-to-end Lean proof of that
part in this package. This is an AI-assisted research result awaiting
independent human review. It concerns exact real vector measurements.
See [SOURCES.md](SOURCES.md) for the limits on priority and text access.

## Reproduce locally

Python 3.10 or later, standard library only, with assertions enabled.
Run from this directory.

```sh
python3 -B local_check.py
python3 -B check.py
python3 -B box.py
python3 -B numeric.py
```

Only the first program is used in the proof. It finds 1,060 masks,
180 distinct-label cases, 30 matching cases, no six-axis extension,
and no survivors among 192 candidates for one or two flat blocks.
The second checks exact collisions by integer elimination. The third
independently searches finite boxes of signals. The last is
an optional numerical stress test. [CHECKS.md](CHECKS.md) describes
the tests and theorem names.

For Lean 4.19.0 with a prebuilt Mathlib v4.19.0 and its dependencies,
put that Lean binary on the search path and set `MATHLIB_ROOT` to the
Mathlib checkout.

```sh
sh verify-lean.sh
```

The script builds the local modules sequentially in `.wpr-build`
and runs [Audit.lean](Audit.lean). The expected axiom list for each
audited theorem is `propext`, `Classical.choice`, `Quot.sound`.
No downloads are needed.
