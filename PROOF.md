# The sharp real measurement count

**Theorem.** A real frame in dimension $n\ge1$ can retrieve weak phase
with $1,2,4$ measurements in dimensions $1,2,3$, respectively, and
$2n-1$ in every dimension $n\ge4$. Each count is minimal.
For arbitrary finite families including the empty one, change only the
first entry to zero.

Here a frame is a spanning list of rows $f_i$ in $\mathbb R^n$.
We write $f_i(x)$ for the dot product. Equal data means
$|f_i(x)|=|f_i(y)|$ for every $i$. Weak phase retrieval (WPR) requires
that all $x_a y_a$ be nonnegative or all be nonpositive whenever the
data agree. Either alternative permits zero entries. See
[SOURCES.md](SOURCES.md) for the precise literature convention.

The conclusions of §§1–3, including the whole dimension-four bound,
have Lean proofs. Sections 4–8 give a mathematical proof for $n\ge5$ with a
small exhaustive integer calculation in §7. All coordinate signs
refer to the original coordinate system.

## 1. Complementary normals and the boundary cases

A normal to a list is any nonzero vector killed by its rows. For a
partition of the row indices take normals $u,v$ to its two sides,
if both exist. Rescale them to have equal $\ell^1$ norms. Then $u+v$
and $u-v$ give equal data. The products tested by WPR are
$u_a^2-v_a^2$. If they all have one weak sign, one of the absolute
lists dominates the other entry by entry. Equality of the sums forces
equality in each position.

Thus WPR implies **proportional absolute coordinates** for every pair
of complementary normals. Conversely, for any equal-data $x,y$ each
row kills $u=x+y$ or $v=x-y$. Assign a row killing both to either side.
If one vector vanishes the claim follows immediately. Otherwise write
$|u_a|=c|v_a|$ for one $c>0$. Then $4x_a y_a=(c^2-1)v_a^2$ for all $a$.
This proves the equivalence, including all zero cases.

If one side has a normal and the other at most $n-2$ rows, impose one
further zero coordinate on the second normal at a nonzero entry of the
first. At most $n-1$ equations still allow a nonzero solution. This
contradicts proportionality. It excludes any list of length below
$2n-2$ for $n\ge2$ by taking sides of sizes at most $n-1,n-2$.
At length $2n-2$ it forces every $n$ rows to be independent (full spark).
Taking the first side to be the entire list also proves that every
WPR family spans if $n\ge2$, regardless of its size. At the threshold,
zeros, repetitions and proportional rows cannot help. Every smaller sublist is independent too.

In one dimension the sign condition holds for any family. A frame
requires one nonzero row. For $n=2,3$ use all sign rows with first
entry $+1$. Averaging the squared measurement times the product of
the row signs at $a,b$ gives $2x_ax_b$ for each $a\ne b$, by cancellation.
Equal products for $x$ and $y$ give
$(x_a y_a)(x_b y_b)=(x_a x_b)^2\ge0$, as required.
For general $n$ take the rows $(1,t,\ldots,t^{n-1})$ at $2n-1$
distinct real nodes. Either $x+y$ or $x-y$ is killed at $n$ nodes
and so is zero by polynomial interpolation.

## 2. No short representation on two coordinates

Assume WPR at $2n-2$ rows. The span of any $n-2$ rows meets each
coordinate plane only at zero.

Indeed let $L$ be a nonzero linear form supported on positions $a,b$
represented by as few rows as possible among such forms, say $s\le n-2$.
Enlarge those rows to a set $U$ of size $n-2$. The complementary $n$
rows form a basis $B$. Let $v_i$ be the dual vectors with
$f_j(v_i)=\delta_{ij}$ for $i,j\in B$. A normal to $U\cup\{i\}$
is killed by $L$. Its partner is $v_i$. By §1, either $L(v_i)=0$
or $L'(v_i)=0$, where $L'$ negates the coefficient at $b$.
This works even with zero entries or a zero coefficient.

Consequently the supports of $L,L'$ in the basis $B$ are disjoint.
The first has size greater than $n-s$, since otherwise its two
representations on disjoint sets of rows contradict full spark.
The second therefore uses fewer than $s$ terms, impossible.

## 3. Six measurements in four dimensions

There are ten unordered partitions into triples. Say that a diagonal
sign matrix $D$, modulo overall negation, fits a partition when it
takes a normal on one side to a scalar multiple of a normal on the
other. It then takes the row span on each side onto the opposite span.
By §1 each partition has at least one fit. Count **all** fits, including
every possible choice on joint zeros.

* The identity fits none by full spark.
* Any two distinct partitions can be oriented as $A,B$ and the result
  of exchanging $i\in A$ with $j\in B$. If $D$ fits both, intersect
  the triple spans on each side. It takes the plane on $A$ minus $i$
  onto the plane on $B$ minus $j$. Full spark makes these intersections
  exact and the two planes disjoint except at zero. A sign flipping
  just one coordinate has a three-dimensional fixed space, impossible.
* If three partitions fit a single $D$, the two exchanges relative
  to the first must use distinct $i$ and distinct $j$, since the
  pair planes in an independent triple are distinct and $D$ is
  invertible. Intersect the two pair planes on each side. Now $D$
  takes one row $f$ to a multiple of a row in the opposite triple.
  For the remaining two-against-two signs, at least one of $f+Df$
  and $f-Df$ is a nonzero vector supported on two positions in the
  span of two rows. This violates §2.

There are four single flips of capacity one and three balanced signs
of capacity two. The total is exactly ten. Every capacity is attained
and each partition has exactly one fit. In particular **no triple normal
has a zero entry**. A free flip at that position would produce another
projectively distinct fit.

For each partition take a normal $u$ on one side. The quadratic on row
space $q(L)=L(u)L(Du)$ vanishes on all six rows. Two different
partitions give nonproportional quadratics. Indeed polarize and evaluate
on two rows in the same triple for the first partition and in different
triples for the second. The first polar value is zero, the second
nonzero by full spark.

The space of quadratics through the rows has dimension four. The six
conditions on the ten coefficients are independent. To isolate one
row, split the other five into a triple and a pair and multiply two
linear forms vanishing respectively on them and nonzero on the chosen
row. Full spark permits both choices.

Here is a second verification used in [Quadrics.lean](Quadrics.lean).
Index the rows from 0. A symmetric bilinear form $B$ vanishing on
each diagonal $(f_i,f_i)$ is determined by the entries $10,20,30,21$.
To check injectivity, set all four entries to zero. Then $f_0$ belongs
to the radical and $H=\operatorname{span}(f_0,f_1,f_2)$ is totally
isotropic. Take a normal $t$ to $H$. For $j=4,5$ the form
$f_3(t)f_j-f_j(t)f_3$ lies in $H$. Expanding its diagonal gives
$B(f_3,f_j)=0$, since both scalar factors are nonzero. Now $f_3$
pairs to zero with $f_0,f_3,f_4,f_5$, a basis. This kills the entire
form since $H$ together with $f_3$ spans. Hence any five such quadratics
are dependent.

But the mixed coefficient at $a,b$ is $(D_{aa}+D_{bb})u_a u_b$.
Its support for a balanced sign is a perfect matching. The three
matchings are disjoint. A single flip gives a triangle. Take two
quadratics for one matching, one each for the other two and one for
a triangle. In any relation the edge of the second matching outside
the triangle eliminates its coefficient. Its other edge eliminates
the triangle. A third-matching edge eliminates that coefficient too.
The two remaining quadratics are nonproportional. This forces five
independent quadratics, a contradiction.

## 4. The simplex for dimensions at least five

Assume $n\ge5$ and $2n-2$ WPR rows. Fix $n-3$ indices $T$. The other
$n+1$ rows have a unique dependence up to scale, with all coefficients
nonzero. Multiply each row by its coefficient so the rows sum to zero.
In the quotient by the span of $T$ write $p_i$ for the images of those
rescaled rows and $r_a$ for the coordinate axes. This quotient is a
three-space. Any three $p_i$ are independent by full spark, and every
$p_i,r_a,r_b$ with $a\ne b$ is independent by §2.

Use as vertices $v_i$ the dual basis to the first $n$ rescaled rows,
and $v_{n+1}=0$. They affinely span $\mathbb R^n$. The difference
$v_i-v_j$ kills every rescaled row except $i,j$. The complementary
normal to $T,i,j$ is given by pulling back $\det(p_i,p_j,\cdot)$.
For a fixed volume form we have
$$
(v_i-v_j)_a=\lambda_{ij}\epsilon_{ij,a}\det(p_i,p_j,r_a),
\qquad \lambda_{ij}>0,\quad \epsilon_{ij,a}\in\{1,-1\}. \tag{1}
$$
Both factors are indexed by unordered edges. Each projective sign list
comes from one complementary partition. Choose it once per partition
even when changing $T$, allowing a global sign change to suit (1).
Either sign works independently at every joint zero. Absolute factors
are fixed by the nonzero entries. Later we may realign a single block,
including at zeros, since conditions proved for arbitrary assignments
still apply to that assignment.

For any triangle $ijk$, summing (1) shows that axes with a fixed
pattern $(\epsilon_{ij,a},\epsilon_{jk,a},\epsilon_{ki,a})$ modulo
negation lie in one plane through the origin. Its defining functional
is nonzero since the three determinant forms are independent. We
will use the fact that **each pattern occurs at most twice**.

## 5. Why any three projected axes are independent

Suppose three are dependent. Rescale them to sum to zero, also rescaling
the corresponding three vertex coordinates in (1). The resulting
three-coordinate vertices $w_i$ affinely span three-space. Normalize
each $p_i$ to height one above the common plane of the three axes,
possible by §2. Write $p_i=o+t_i$ with $t_i$ of height zero. The
unsigned determinant lists before applying edge signs are differences
$z_i-z_j$, where $z_i=(\det(t_i,o,r_a))_a$ on the three positions.
The map from the height-zero plane onto the coordinate-sum-zero plane
is an isomorphism. No three $z_i$ are collinear. Every $w$ difference
is nonzero and is a signed scalar copy of the corresponding $z$ difference.

These differences lie in four planes, the sign images of the sum-zero
plane. At any vertex there are at least five incident edges, so two
lie in the same plane. Take all vertices in that translate, at least
three, and change coordinate signs on $w$ so its direction is
sum-zero. Within this set the differences are ordinary scalar multiples
of the $z$ differences. Indeed if a triple sums to zero before and after
a sign change, the changed and unchanged parts each sum to zero. One
has at most one entry. Thus only a global sign matters. Closing each
triangle forces its three scalars equal by noncollinearity, hence one
scalar works throughout the translate. Normalize by scaling and
translation so $w_i=z_i$ on this base set.

There is an outsider $u$ by affine spanning. It cannot join two base
vertices $i,j$ in the same other plane. If it did, reflecting one
coordinate $a$ would make that triangle sum-zero in differences.
The side $ij$ has zero in that coordinate since it lies in both
planes. Thus the reflected triangle has scalar one, giving
$w_u-w_i=D_a(z_u-z_i)$ for this single reflection. Take a third
base vertex $k$. Put $s=(z_u-z_i)_a$, $t=(z_k-z_i)_a$.
Both are nonzero by the outsider condition and noncollinearity,
respectively. Off $a$, $w_u-w_k$ agrees with $z_u-z_k$ and one of
these entries is nonzero since the latter difference sums to zero.
The absolute scalar is therefore one, requiring $|s+t|=|s-t|$, impossible.

It follows that the base has exactly three vertices. Every outsider
uses all three other planes once each, with no choice left even at zeros.
Write
$$
H(w)=(w_1+w_2+w_3)/2,\qquad N_a(w)=H(w)-w_a.
$$
The four planes are the kernels of $H,N_1,N_2,N_3$, and $H=\sum N_a$.
In the three-by-three table of base values of $N_a$, every outsider
selects one value per column, using each row once. This permutation
determines the outsider since $w_a=H-N_a$. There are at least three
distinct outsiders. A repeat in any column would force **every**
outsider to use the remaining row in that column, since either repeated
entry gives two connections in the same plane. At most two permutations
would remain. Thus the entries in each column are distinct.

Three outsiders cannot be of the same permutation parity. Their
selections would be pairwise disjoint, so they could meet each other
only through equality of $H$. The three heights would sum to the sum
of the entire table, three times the base height. This puts them on
the base. Hence one outsider differs by a transposition from at least
two others.

Translate this outsider to zero, order the rows so it selects the
diagonal, and scale the base height to one. Use the same translation
and scale on $z$, so equality on the base persists. The table is now
$$
\begin{pmatrix}0&a&1-a\\ b&0&1-b\\ c&1-c&0\end{pmatrix},
$$
with nonzero off-diagonal entries. Write $(x,y,z)$ for the corresponding
point of the planar configuration at the selected outsider, of sum two.
The first base vertex is $(1,1-a,a)$. Reflecting the first edge to
sum-zero as above and comparing its first entry gives
$(y,z)=(2-x)(1-a,a)$. The other two rows give
$(x,z)=(2-y)(1-b,b)$ and $(x,y)=(2-z)(1-c,c)$.
No factor $2-x,2-y,2-z$ vanishes, since that would force two zeros
and contradict another row. Taking ratios gives
$$
a(1-b)c=(1-a)b(1-c). \tag{2}
$$
For another outsider selecting the transposition of rows 1 and 2,
subtract $(b,a,0)$ from each row and swap these rows. The common
scale cancels from the equality of the two cyclic products (2).
The result is
$$
a(1-a)(c-b)=(1-b)b(1-c-a).
$$
Equation (2) gives $c=b(1-a)/(a+b-2ab)$, with nonzero numerator
and denominator. Substitution and cancellation of $ab(1-a)(1-b)$
gives $1-2a=1-2b$. Thus $a=b$, equivalently $x=y$ by the displayed
ratios. Simultaneous relabeling of rows and coordinates applies this
to either other transposition. Two different transpositions force
$x=y=z$, giving repeated off-diagonal halves, impossible.
This proves independence and hence the triangle bound in §4.

## 6. Four vertices

Call a four-set **flat** if
$$
\lambda_{ij}\lambda_{kl}=\lambda_{ik}\lambda_{jl}=\lambda_{il}\lambda_{jk}. \tag{3}
$$
This is equivalent to being able to rescale its $p_i$ so that all
six absolute factors become one. Solve $s_i s_j=\lambda_{ij}$ on a
triangle by positive square roots, then use (3) for the fourth scale.
Such positive scales are unique. Arbitrary rescaling of representatives
preserves the test.

**Near agreement forces flatness.** Fix two axes $a,b$. If
$\epsilon_{ij,a}\epsilon_{ij,b}$ is constant on five edges of the
four-set, normalize the $p_i$ to height one above the plane of $r_a,r_b$
using §2. The two determinants become differences of planar points with
no three collinear, by the expansion in §5 with two independent axes.
After a fixed sign change on one coordinate, the five projected vertex
differences are ordinary scalar multiples of these differences. The
two complete triangles share an edge, so their scalars coincide. Taking
differences gives the sixth with the same scalar. The two determinant
entries cannot both vanish. Thus (3) holds in this chart and in the
original chart.

**Flat blocks have three classes.** Normalize a flat four-set. For
each $a$ project the four $p_i$ along $r_a$ to two dimensions with
area form $\det(p_i,p_j,r_a)$. Its absolute two-column minors equal
those of the array with columns $(1,(v_i)_a)$. Both arrays have rank
two. Two such arrays differ by a row transformation of determinant of
absolute value one and by column signs. Indeed normalize two independent
columns to the identity in each. The remaining entries agree in
absolute value. A row sign aligns the relative signs within one column
having two nonzero entries, if there is one. All other such columns
must agree in relative sign by their minors with that column, since
$|s+t|\ne|s-t|$ for $st\ne0$. Column signs finish the alignment,
including the identity columns and columns with zeros.

The constant first row of the second array therefore gives a linear
functional $L_a$ annihilating $r_a$ with
$L_a(p_i)=\sigma_{ia}\in\{1,-1\}$. Also the edge signs on this
block may be chosen as $\eta_a\sigma_{ia}\sigma_{ja}$ up to a global
sign per edge, with $\eta_a$ fixed for that coordinate. This statement
allows realignment at zeros.

Change signs of the four normalized $p_i$ to make their unique
dependence positive. Every list of four signs up to negation picks
half the total coefficient weight. If a singleton does, it gives
the only split. Otherwise only the three pair splits are possible.
Each split determines its functional up to sign, so at most two
axes realize it by §5. At least five axes require all three splits.
Their equal-weight equations force all coefficients equal. We have proved
that the four normalized $p_i$ can be signed to sum to zero, and that
$n\le6$. On five axes the classes have sizes $2,2,1$, including after
deleting any one of six axes.

Two flat blocks cannot share three vertices. The scales agree on the
common triangle. The fourth point in either block is a signed sum of
the common three. Two different projective possibilities can be signed
to differ in exactly one summand, making the two points dependent with
that summand. Identical possibilities are excluded too.

## 7. An exhaustive calculation on six vertices

Use any six vertices and any five axes. There are 15 edges. On each
edge multiply all signs by the reference axis sign, giving one zero
bit column and four 15-bit columns (one bit per edge). Complementing
an entire column preserves the tests below. For two columns their XOR
records disagreement.

1. On every nonflat four-set the XOR has weight 2, 3 or 4 by §6.
2. On every triangle, identify a three-bit restriction with its
   complement. Each resulting class has multiplicity at most two by §5.

The following finite claims are verified by [local_check.py](local_check.py).
All loops are exhaustive. No tests of real numbers enter.

* **No flat four-set.** Normalize the four columns to zero on edge
  $01$. Of $2^{14}$ masks, 1,060 satisfy test 1 against the reference
  column. Form the graph joining two masks when their XOR passes.
  Intersect lists of higher-numbered neighbors to enumerate all
  four-cliques. There are 210. In 180 the 15 edge signs are distinct
  modulo negation. In 30 they form five perfect matchings, with one
  sign per matching, each a different single flip away from the same
  projective sign. There are no five-cliques, so six axes are impossible
  in this case. This count uses only test 1.
* **One or two flat four-sets.** By the last observation of §6 their
  complementary pairs among the six are disjoint. Permit both $0123$
  and $0145$ to be flat, and align just the first. Choose the reference
  axis in a doubled class. On the first block the other four columns
  are, up to order and complementation, $0,u,u,v$ with $u,v$ two
  different balanced cuts. Such a cut is one on the four edges across
  a pair split and zero on the other two. This follows by multiplying
  two four-sign lists from §6. Try all six ordered choices. Extend
  the four columns arbitrarily on the other nine edges subject to
  test 1 on the thirteen required nonflat sets. Exactly 192 tuples
  survive, none passing test 2. Permitting a second exception also
  covers just one flat block.

Only three flat blocks could remain, since their complementary pairs
are disjoint. The next argument rules them out locally. In particular
it avoids a global enumeration of matchings, sign choices on shared
edges and ranks of logarithmic equations.

## 8. Finishing the argument

If three blocks are flat, the six vertices form three pairs, every
two pairs making a flat block. [The three-block lemma](THREE.md)
excludes this by expanding squared edge differences in the three
blocks. The argument uses no choices of edge signs.

Thus every six-set has no flat block. Six axes are impossible by §7,
so only $n=5$ remains. For each fixed pair $T$ the other six indices
are exactly the six vertices. We exclude the matching alternative.

Apply the common central sign matrix to all vertices, then map to the
plane by evaluating the two rows of $T$. The six images affinely span
this plane. An edge whose label differs from the central sign in
coordinate $a$ maps to a vector parallel to the image of that
coordinate axis, possibly zero. Indeed after correcting the single
flip the edge annihilates $T$ by (1). The five axis images under the
two-row map are nonzero and pairwise independent. Otherwise a nonzero
combination of the rows in $T$ would vanish in two positions and so
lie in the span of the other three axes, contrary to §5. The initial
sign change leaves these directions unchanged.

The six images are distinct. If two coincide, a third point elsewhere
sees them along the same direction, though their incident edges have
different labels. Each of the five directions now matches the six
points in three disjoint pairs, with no collinear triple. Rotate a
generic linear projection on the plane through half a turn. Each time
the order changes there are exactly three simultaneous pair ties, no
triple tie, and hence the three adjacent rank pairs $(1,2),(3,4),(5,6)$
exchange places. Such changes cannot reverse the entire order, as the
half-turn requires.

For the final alternative the fifteen signs are distinct for every
$T$. Fix the choices at zeros globally as in §4. Any two distinct
unordered partitions of the eight rows into fours can be oriented so
their first sides intersect in at least two indices. Take a pair $T$
in that intersection. These two partitions appear as different edges
at $T$, hence have different projective signs. This requires
$\binom84/2=35$ signs, but only $2^4=16$ exist. The contradiction
finishes the proof.

## What the computation certifies

The only finite case check needed beyond ordinary small arithmetic is
in §7. It can be run by `python3 -B local_check.py`. Its two graph and
mask calculations have no random input and no floating-point operations.
The searches in `check.py` and `numeric.py` are independent diagnostics.
The sign enumeration in dimension four is internal to Lean.
