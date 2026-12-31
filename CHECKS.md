# Verification guide

## Proof dependencies

| Result | Checked by |
|---|---|
| One sign on common support, including zero signals | `Weak.common_support` |
| Proportional absolute lists for complementary normals, both directions | `Weak.reduction` |
| General lower bound $2n-2$ for $n\ge2$, full spark at equality | `Weak.few`, `Weak.spark` |
| No nonzero form supported on a coordinate pair in the span of $n-2$ rows | `Weak.no_short` |
| All ten four-dimensional sign fits counted, no free signs | `Weak.saturate`, `Weak.no_zero` |
| Any five quadratics through six full-spark rows in dimension four are dependent | `Weak.dependence` |
| Independence of the five forced quadratics | `Weak.independent` |
| Arbitrary real linear measurements in dimension four require at least seven | `Weak.four_lower` |
| Four or more independent common quadratics in dimension four give a bad signal pair | `Weak.Rank.bad_pair` |
| All positive dimensions admit $2n-1$ rows | `Weak.upper_all` |
| Exact minima for families and frames through dimension four | `Weak.small_minima`, `Weak.frame_minima` |
| Displayed six rows with exact real data | `Weak.witness`, `Weak.printed_fails` |
| Transposition identity, cross determinant and coefficient comparisons | `Weak.Blocks` in [Algebra.lean](Algebra.lean) |
| Full geometry for $n\ge5$ | [Written proof](PROOF.md), [three-block lemma](THREE.md) |
| Six-vertex enumeration | [local_check.py](local_check.py) |

`V n` means `Fin n → ℝ`, and `Rows n m` is a list indexed by `Fin m`
of real linear forms on it. `row` builds a linear form by the ordinary
sum of products. Thus the lower bound includes every list of vectors,
without a genericity or distinctness assumption. `Frame` means trivial
common kernel, equivalent here to spanning by the rows. `Quad` represents
a map $Q$ from row forms to vectors with $L(QM)=M(QL)$ when `Sym Q`
holds. This condition alone implies linearity by testing against all
coordinate forms. Its quadratic is $L(QL)$. Testing the polar form
in `Rank.Free` is equivalent to testing the quadratic over the reals
by polarization.

The Lean audit is internal to Lean 4.19.0 with Mathlib v4.19.0.
There are no proof placeholders, added axioms or native decision oracles.
The dimension-four finite evaluations use ordinary kernel reduction.

## Exact checks separate from the proof

`check.py` has an integer kernel algorithm. To impose a new row it keeps
a pivot vector with nonzero evaluation and eliminates that evaluation
from every other basis vector. Primitive rescaling does not change
the span. It enumerates unordered bipartitions with no assumption
of full spark. A nontrivial pair of kernels fails if some absolute
coordinate profiles disagree after equalizing the sums. If either
kernel has dimension at least two, the code can also force a zero
at a prescribed common position. It returns the actual sum and
difference signals and verifies their data and sign violation.
Every printed-witness magnitude was separately recomputed by direct
signal enumeration on $[-2,2]^4$ and by Lean.

The ternary alphabet is $\{-1,0,1\}$. Retain one row on each line
by making the first nonzero entry positive, also keeping the zero
row. Enumerate multisets, so repetitions are present. On pure sign
rows retain first coordinate positive and enumerate all distinct
subsets. Repetitions at the threshold fail by §1.

| Grid | Rows | Tested | Passed |
|---|---:|---:|---:|
| Ternary, dimension 2 | 1 | 5 | 0 |
| Ternary, dimension 2 | 2 | 15 | 1 |
| Ternary, dimension 3 | 3 | 560 | 0 |
| Ternary, dimension 3 | 4 | 2,380 | 1 |
| Sign rows, dimension 4 | 6 | 28 | 0 |
| Sign rows, dimension 5 | 8 | 12,870 | 0 |

The two winners are the sign controls. The program also checks twelve
parameter choices in the three-dimensional family and a perturbed
failure for each. It tests 128 integer arrays per dimension in 4 and
5 (seed 314159, entries from $-9$ to 9). Every one was full spark and
failed. The Vandermonde controls in dimensions 2 through 5 pass.

## A second computation directly on signals

[box.py](box.py) uses no complementary normals. It forms magnitude lists
for every nonzero integer signal in a symmetric box, keeping just one
signal in each global-sign pair. For every pair with incompatible signs
it marks the mask of all rows on which the magnitudes agree. Marking
all subsets by deleting one bit at a time transfers actual witnesses
to every covered family. Every assigned witness is checked directly.

Radius 2 suffices for all 28 and 12,870 sign families in dimensions
four and five. At that radius, the two-dimensional grids with one
and two rows leave 2 and 9 families unresolved. The three-dimensional
grids with three and four rows leave 20 and 329. At radius 4 only
the two proven winners remain across all those smaller grids.
Absence of a collision in a box alone cannot certify retrieval.

## Floating-point search

`numeric.py` uses normalized rows. For each equal split, modified
Gram–Schmidt gives the diagonal of the projector onto each normal
line. Each entry equals a squared coordinate of a unit normal. Minimize
the average over splits of the squared Euclidean discrepancy, with
two perturbed sign starts and two Gaussian starts. Each start tests
400 single-row updates. Keep the smallest maximum coordinate discrepancy
over all evaluated arrays. The fixed screen requires this discrepancy
to be at most $10^{-8}$ and all square row submatrices to have least
singular value greater than $10^{-6}$. The latter test uses positive
Cholesky pivots after subtracting $10^{-12}I$ from each row Gram matrix.

Both small positive controls passed. Among 1,604 arrays per dimension,
the best observed maximum discrepancies were about 0.001596 and 0.008415
in dimensions four and five. Both best arrays passed the conditioning
screen. Rounding each at scales 1, 5, 100 and 10,000 yielded eight
exactly rejected arrays. These floating-point observations depend on
platform and rounding. Arbitrarily small errors can result from
ill-conditioning or coordinate rescaling. No quantitative gap follows.
