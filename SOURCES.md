# Which definition and which result?

**Same definition.** In the real case the common phase is one number in
$\{+1,-1\}$ for a pair of signals. All measurements are compared. Only
coordinates in the intersection of the two supports constrain the answer.

## Text of the condition

Botelho-Andrade, Casazza, Ghoreishi, Jose and Tremain,
[*Weak phase retrieval and phaseless reconstruction*, Definition 3.1, p. 4](https://arxiv.org/pdf/1612.08018#page=4)
give the following clause, with mathematical typesetting restored.

> weakly have the same phase if there is a $|\theta|=1$ so that
> $\operatorname{phase}(a_i)=\theta\operatorname{phase}(b_i)$, for all $i=1,2,\ldots,m$, for which $a_i\ne0\ne b_i$.

There is an indexing slip in Definition 3.2 of that version. It indexes
the family through $n$ but the data through $m$, the dimension. The proof
of Corollary 3.5 uses all $n$ measurements. The earlier
[Botelho-Andrade, Casazza, Nguyen and Tremain, Definitions 4.1–4.2](https://arxiv.org/pdf/1507.05815#page=7)
uses the same support clause and also has the index discrepancy.
The later wording resolves it explicitly. With $m$ now the number of
vectors, [Casazza and Akrami, *Classifying weak phase retrieval*, Definitions 6–7](https://arxiv.org/pdf/2301.03520#page=3)
finish the definition as follows.

> with $|\langle x,x_i\rangle|=|\langle y,x_i\rangle|$ for all $i\in[m]$, then $x$ and $y$ weakly have the same phase.

See also [Casazza et al., Definitions 9–10](https://arxiv.org/pdf/2110.06868#page=4)
and [Arabyani-Neyshaburi, Arefijamaal and Kamyabi-Gol, paragraph preceding Definition 1.6 and Definition 1.6](https://arxiv.org/pdf/2301.05045#page=4).
The former explicitly includes comparison to the zero vector. The latter
separates the ordinary complement property (Theorem 1.4) from the weak
condition. In the real case $a_i b_i>0$ means equal signs and $a_i b_i<0$
means opposite signs. Thus the clause is precisely `Weak.Agree` in
[Reduction.lean](Reduction.lean). A product of zero satisfies either weak
inequality. With empty intersection either sign works.

For instance $(1,0),(1,1)$ satisfy this phase comparison but have
different supports. The pair $(1,2),(2,1)$ satisfies it without recovering
the magnitudes on the common support. Requiring common-support amplitude
recovery (weak phaseless reconstruction), exact equality up to sign
(ordinary phase retrieval), or equality of supports changes the problem.
The complement property requires that at least one side of every partition
span. It characterizes ordinary real phase retrieval. The two-row weak
example in dimension two already fails that property.

## Prior art and scope of the check

* The [2016 preprint, §§3 and 5](https://arxiv.org/pdf/1612.08018)
  gives the $2n-2$ lower bound, full spark at that size and the four-row
  construction in dimension three. The article appeared as
  [*Weak Phase Retrieval*, Springer, 2018, pp. 221–234](https://doi.org/10.1007/978-3-319-69802-1_7).
  The [publisher preview](https://link.springer.com/chapter/10.1007/978-3-319-69802-1_7)
  verifies the bibliographic record and abstract. Its restricted pages
  were unavailable for comparison. The correction here identifies the
  exact public display on [p. 12 of the preprint](https://arxiv.org/pdf/1612.08018#page=12),
  also printed in [Ghoreishi’s thesis, Example 4.1.2, p. 21](https://mospace.umsystem.edu/bitstreams/be517b21-6aaf-4f83-b052-f3fdab6822ef/download#page=26).
* [Casazza et al., Problem 9.2](https://arxiv.org/pdf/2110.06868#page=15)
  asks for $2n-2$ vectors for every $n\ge5$. The preceding paragraph
  counts dimension four as known. See also the
  [later classification](https://arxiv.org/pdf/2301.03520) for
  complementary normals and obstructions with prescribed measurements.
  The $2n-1$ in Corollary 1 there pertains to ordinary retrieval.
* The public [*Three limits in finite phase retrieval*, Part 1](https://github.com/dIHlHIb/phase-retrieval-limits#real-frames)
  already gives $2n-1$ for $n\ge9$ using a simplex. It already refutes
  the universal existence statement. The additional dimensions here
  are **4 through 8**. The present argument also covers all larger $n$.
  The dimension-four proof and the simplex reductions develop the
  supplied research draft. The four-test argument and the exclusion of
  three flat blocks below give independent checks of its conclusions.
* Search date 2026-12-31 UTC. Searches of the public web and arXiv
  full text covered the titles and authors above, “weak phase retrieval”
  with “complement property”, “weak phase retrievable frames”, “minimum”,
  “2n-2”, “2n-1”, “six vectors”, “counterexample”, “correction” and
  “erratum”, including searches directed at preprint and code repositories.
  I found no earlier general threshold beginning at four and no explicit
  correction to this six-row display. This records the search result.
  Indexing gaps, inaccessible text and unpublished work limit priority
  inferences.

One especially relevant limit on the search is Akrami, Rahimi, Daraby
and Hasankhani Fard, [*Weak phase retrieval by vectors in* $\mathbb R^3$
*and* $\mathbb R^4$](https://www.magiran.com/paper/2543351/weak-phase-retrieval-by-vectors-in-mathbb-r-3-and-mathbb-r-4?lang=en),
*Wavelets and Linear Algebra* 9(2), 127–151,
[DOI 10.22072/wala.2022.551435.1378](https://doi.org/10.22072/wala.2022.551435.1378).
The [Persian abstract](https://www.magiran.com/volume/198720) announces
a classification in dimension three and further discussion of dimension
four. I could verify the abstracts only. I cannot exclude a prior
four-dimensional observation there. No priority claim is made for
the three-dimensional check or for first noticing the error.
