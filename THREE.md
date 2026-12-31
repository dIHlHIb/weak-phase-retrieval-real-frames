# Excluding three flat blocks on six vertices

This lemma uses only (1) of [PROOF.md](PROOF.md), independence of any
three projected axes, independence of any three projected rows and
the normalization of a flat block from §6. It works with any five axes.
All edge calculations below use squares, so aligned signs on overlapping
blocks are unnecessary.

Suppose the six vertices are three pairs $A,B,C$ and each union of two
pairs is flat. Order the two vertices of each pair once and for all
by $+,-$. In each coordinate separately let $h_A$ be the **sum** and
$d_A$ the **difference** of the two vertex entries, so that these
entries are $(h_A+\sigma d_A)/2$ for $\sigma=\pm1$. Define a fixed
linear form on the quotient using the original representatives,
$$
s_A(r)=\lambda_{A+\,A-}\det(p_{A+},p_{A-},r),
$$
and likewise for $B,C$. Thus at any projected axis $r$ we have
$d_A^2=s_A(r)^2$, etc. The kernels are three distinct planes. Below
write $s_A$ for the value at the axis when no confusion is possible.

## 1. Two types of coordinates

Normalize block $AB$ as in §6. Sign its four rescaled points to sum to
zero and write them as $X+\sigma Y,-X+\tau Z$, respectively. The
vectors $X,Y,Z$ are independent, since the block has rank three.
Put
$$
U=-2\det(X,Y,r),\quad V=2\det(X,Z,r),\quad R=2\det(Y,Z,r).
$$
As linear forms $U,V$ equal $s_A,s_B$ up to fixed signs, by the
within-pair edges and the normalization. Expanding the four cross-edge
determinants and multiplying inside the square by $2\sigma\tau$ gives
$$
(h_A-h_B+\sigma d_A-\tau d_B)^2
 = (R+\sigma V-\tau U)^2. \tag{4}
$$
Comparing constant and linear terms as functions of the independent
signs gives $(h_A-h_B)^2=R^2$ and $(h_A-h_B)d_A=RV$.
Thus if $h_A\ne h_B$ then $|d_A|=|d_B|$.

Call an axis of type H if all three sums agree. For any other axis the
unequal pairs of sums connect the three indices. All three differences
therefore have equal absolute value. Call these axes type D. Every H
axis lies in the plane $R=0$ for each block, so there are at most two.

In fact there is at most **one** H axis. If there are two, the plane
spanned by them is $\operatorname{span}(Y,Z)$ on each block. Its
intersection with $\ker s_A=\operatorname{span}(X,Y)$ determines
the line of $Y$, independently of the partner of $A$. This determines
the line of $X$ as well. Indeed the two fixed projective points
$p_{A+},p_{A-}$ have representatives $X+Y,X-Y$. Their relative scaling
is uniquely determined by requiring their difference to be on the
given line of $Y$, since they are independent. Hence the three
pair planes $\ker s_A,\ker s_B,\ker s_C$ share the line of $X$.

That concurrence is impossible as soon as there are at least three
D axes. To see this, the map $s=(s_A,s_B,s_C)$ would have rank two.
The nonzero images of D axes lie on the four projective directions
$(1,\pm1,\pm1)$, any three independent. A rank-two image permits at
most two such directions. These two share one relation
$s_i=\pm s_j$ between two entries, and the same is true with just
one direction. The relation also holds at zero images. The corresponding
nonzero form $s_i\mp s_j$ would annihilate three axes, impossible.
Rank one is already excluded by distinct kernels.

## 2. Four directions force a contradiction

We have rank three and at least four D axes among the five. All three
values are nonzero on every D axis. Their projective images must give
all four sign directions, because $s$ is invertible and any two axes
are independent. Use $s$ as coordinates. We may negate its three
components independently. Choose the signs so that on one D axis
$d_i=s_i$ for all three pairs.

On block $AB$ the line common to the two pair planes is the third
coordinate axis. Rescale all four normalized points together to make
$X=(0,0,1)$. In the coordinate order $A,B,C$ they now read
$$
(0,\sigma y,1+\sigma w),\qquad (\tau z,0,-1+\tau v).
$$
Here $y,z\ne0$. Equation (1) in absolute value has one common
positive multiplier $K$ for all six determinants in these coordinates,
absorbing both the change of volume form and the common rescaling.
The two within-pair determinants give $2K|y|=2K|z|=1$.
Set $\rho=y/z=\pm1$. The four cross-edge equations become
$$
(h_A-h_B+\sigma d_A-\tau d_B)^2
 = (g-\sigma s_B+\tau\rho s_A)^2,\qquad
 g=y s_C-ws_B-\rho v s_A. \tag{5}
$$
For example the cross determinant before taking absolute values is
$-\sigma\tau z(g-\sigma s_B+\tau\rho s_A)$.
The $\sigma\tau$ coefficient gives $d_A d_B=\rho s_A s_B$.
By the chosen D axis, $\rho=1$ on every block. Therefore on each
D axis a common sign $\eta$ gives $d_i=\eta s_i$ for all three pairs.

Write $s_i=t e_i$ on a D axis with $t>0$, $e_i=\pm1$. The coefficient
of $\sigma$ in (5) yields
$$
\frac{h_A-h_B}{\eta t} =
 w_{AB} e_A + v_{AB} e_B - y_{AB} e_A e_B e_C. \tag{6}
$$
The notation distinguishes the parameters of each cyclically ordered
block. Adding (6) over $AB,BC,CA$ gives zero. The four functions
$e_A,e_B,e_C,e_A e_B e_C$ are linearly independent on representatives
of the four projective sign directions. Negating a representative
negates its entire row, and taking $e_A=1$ gives the four orthogonal
columns of a sign matrix. Hence $w_{AB}+v_{CA}=0$ and its cyclic
variants.

For the two fixed points of pair $A$, let $r_+,r_-$ denote their
ratios of coordinates $C/B$. Both are finite and nonzero since no
point of $A$ belongs to the plane of $B$ or of $C$. They are distinct.
The first display of this section gives
$$
w_{AB}=\frac{r_++r_-}{r_+-r_-},\qquad
v_{CA}=-\frac{1/r_++1/r_-}{1/r_+-1/r_-}=w_{AB}.
$$
The second formula uses $A$ as the second pair in coordinate order
$C,A,B$ with the same vertex order. All $w,v$ are therefore zero.

If any H axis exists, the constant term in (5) gives $g=0$ there
for each block, forcing all three $s_i=0$, impossible. If none exists,
five D axes give five distinct directions among four, also impossible.
This proves the lemma.
