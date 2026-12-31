# Extra checks at the boundary

## Which five quadratics?

For any finite family in $\mathbb R^4$, **five independent homogeneous
quadratics vanishing on every measurement row** already imply a bad
pair. View each squared measurement as a linear functional on symmetric
matrices via $X\mapsto f_i^T X f_i$. The dimension of that space is
ten, so the image has dimension at most five. Select at most five
independent measurements spanning the squared measurements. By §1 of
[the proof](PROOF.md) these fail WPR. Any bad pair for the subfamily
automatically agrees in all remaining squared data. This argument
requires neither six rows nor full spark. It gives an explicit way
to find the pair using the wide side of a partition.

After proving the seven-row bound this improves to **four** independent
common quadratics. The same compression gives at most six necessary
measurements. This threshold is sharp since seven Vandermonde rows give
WPR and leave at least three independent quadratics. For a second proof,
[Rank.lean](Rank.lean) starts with any independent family vanishing
on the rows. Grow a sublist one row at a time. At each size below seven
there are equal-data signals with a sign conflict on that sublist.
Some row of a WPR family separates them. Adjoin this row and the
difference of their squared linear forms, which vanishes on earlier
rows but is nonzero on the new one. The resulting triangular evaluations
make these seven new quadratics independent modulo all the original
ones. Ten symmetric entries leave room for at most three original
quadratics.

The dimension and common vanishing hypothesis matter. In dimension
five, nine Vandermonde rows retrieve the whole vector up to sign but
at least $15-9=6$ independent homogeneous quadratics vanish on them.
For the initial four-dimensional bound Lean uses the direct implication
from full spark of six rows to dependence of any five such quadratics.

## Where the six-row computation loses a term

Use the ordering of the [public manuscript, pp. 12–13](https://arxiv.org/pdf/1612.08018#page=12)
and number coordinates from one. Each expanded half-square contains
$S=\sum a_i^2/2$. The row differences in Step 2 cancel $S$ and
recover $a_1a_3,a_2a_3,a_3a_4$. Returning to the original equations
in Step 3 and removing these mixed terms leaves $S$ in **each** row.
Thus adding two such rows and multiplying by $-1/2$ in Step 4 yields
the indicated product **minus** $S$. Here the two signals have
$S=9/2$ and $3/2$. Their first-pair products are 4 and 1. Both
quantities after subtraction are $-1/2$.

This also explains why a search restricted to signals with no zeros
misses the problem. The three recovered products force common signs
up to one flip if both third entries are nonzero. If just one third
entry is nonzero, that signal has all other entries zero. Any bad pair
must have **both third entries zero**.

## Four rows in dimension three

Here is an independent algebraic check extending the ternary search.
Up to permuting and nonzero rescaling of rows and coordinates, precisely
the following four-row families work, with $c>0$,
$$
 (1,1,1),\quad(1,-1,-1),\quad(c,1,-1),\quad(c,-1,1).
$$
These operations preserve WPR. Squaring and subtracting within each
displayed pair gives $4x_1(x_2+x_3)$ and $4c x_1(x_2-x_3)$.
Thus both $x_1x_2$ and $x_1x_3$ are known. If both first entries are
nonzero, these products settle WPR. If exactly one is nonzero, that
signal vanishes off the first coordinate. If both are zero the two
absolute sums and differences determine $x_2x_3$.

For necessity, rescale the four full-spark rows to sum to zero and
use the tetrahedron of dual vertices from §4 of the proof (here $T$
is empty). Write
$$
u=v_1+v_2-v_3-v_4,\quad v=v_1-v_2+v_3-v_4,\quad
w=v_1-v_2-v_3+v_4 .
$$
They are independent by affine independence. Opposite edges are
complementary normals. For each pair $p,q$ among $u,v,w$ we therefore
have $|p+q|=t|p-q|$ entrywise for some $t>0$. Either $t=1$ and the
supports are disjoint, or the supports coincide and the ratios $q_i/p_i$
on them belong to $\{r,1/r\}$ for one real $r$ with $|r|\ne0,1$.

All three cannot have equal support. Otherwise this support is full.
At each position consider the three numbers
$\log|u_i|,\log|v_i|,\log|w_i|$. Their three pairwise distances are
fixed across positions. The three labelled points on the line are
determined up to translation and reflection, and the relative signs
are fixed since $r$ and $1/r$ have the same sign. Thus the three rows
of the matrix with columns $u,v,w$ have at most two projective
directions, impossible.

Consequently one vector, say $u$, occupies a singleton coordinate
and the others span the complementary plane. Let $U,V,W$ be the
dual basis. The four original rescaled rows are proportional to
$U+V+W,U-V-W,-U+V-W,-U-V+W$, as evaluation on $u,v,w$ shows.
In the coordinate plane, $V+W$ kills $v-w$ and $V-W$ kills $v+w$.
The two latter vectors have proportional entrywise absolute values,
so their planar normals do too. Neither position of these normals
can vanish by independence. After diagonal scaling the two forms
are proportional to $(1,1)$ and $(1,-1)$. Normalizing the four rows,
exchanging the last two as needed, gives the stated parameterization.
See [SOURCES.md](SOURCES.md) for prior classification work.
