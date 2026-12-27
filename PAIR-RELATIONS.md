# What one Mahler measure records about a monomial map

The [prime-indexed product](PRIMITIVE-ROWS.md) has a precise interpretation in every rank. The statements below use the same polynomial $P_k$ for all matrices with $k$ columns. Each factor is indexed by an ordered pair $(i,j)$ and a sign. Its prime $p_{ij\epsilon}$ is distinct from the primes of the other factors.

Let $A$ and $B$ be integer matrices with $k$ columns and any numbers of rows, possibly different. Denote the columns by $A_i$ and $B_i$. Let $P_A$ stand for the restriction of $P_k$ by the monomial substitution defined by $A$.

**Theorem.** The following are equivalent.

1. $m(P_A)=m(P_B)$.
2. For every pair of coordinates $i,j$, the two projected images of the tori in $\mathbb T^2$ agree.
3. For every $i,j$ and every $a,b\in\mathbb Z$ we have $a A_i=b A_j$ if and only if $a B_i=b B_j$.

In particular the one real number $m(P_A)$ detects all zero columns, partitions the nonzero columns into parallel classes and determines the signed rational ratio within every class.

See [`all_two_coordinate_images`](Smyth/MatrixResult.lean) and [`all_binary_relations`](Smyth/Equation.lean). The notation in Lean stores a matrix by columns. [`output_product`](Smyth/MatrixIntegral.lean) proves that the additive-circle definition is precisely the monomial substitution.

## Proof

Write $\mathbb T=\mathbb R/\mathbb Z$ additively. The image of the homomorphism $t\mapsto(A_i\cdot t,A_j\cdot t)$ is the whole two-torus if a two-row minor is nonzero. To see this, solve the two equations using the adjugate of that minor and surjectivity of multiplication by its nonzero determinant on $\mathbb T$. When all minors vanish, the image is parametrized by $x\mapsto(cx,dx)$ for integers $c,d$. One may take a nonzero row of the two-column matrix, since multiplication by any nonzero integer is surjective. The zero pair gives the trivial image. These are the lemmas in [`Plane.lean`](Smyth/Plane.lean).

Two homomorphisms of compact tori with equal image give equal normalized averages of any continuous function on the image. For a direct proof integrate $L(f(x)+g(y))$ in both orders. Each inner integral is invariant under translation by the other image, by the equality of the images. The factors are nonvanishing on the whole torus, so this applies to the logarithms of their norms. See [`Torus.lean`](Smyth/Torus.lean).

If the projection is the whole plane, both signs give multiplicative measure $2p$ by the disk mean value property, integrating in one variable at a time. For a one-parameter image $(cx,dx)$ the [one-variable computation](PRIMITIVE-ROWS.md) applies. The corresponding fractional rate at the assigned prime is

$$
\begin{cases}
|c|/(|c|+|d|) & \epsilon cd < 0,\\
0 & \text{otherwise}.
\end{cases}
$$

For every other prime the rate is an integer. The mean and rate computations are in [`PairMean.lean`](Smyth/PairMean.lean).

The negative-sign diagonal test detects whether a column is nonzero. With both columns nonzero, no fractional rate for either sign means that their projection has rank two. Otherwise the sign and the fractional part determine the rational slope. This recovers the entire pairwise image from equality of the two measures. Conversely equality of the images suffices to give termwise equality of the averages.

Finally, $a A_i=b A_j$ holds exactly when $ax=by$ throughout the two-coordinate image. In the reverse direction, if a pair is dependent, any nonzero row gives the defining proportionality relation. Applying this relation to the second matrix puts its image in the same one-parameter subgroup, by divisibility of $\mathbb T$. Zero columns are detected by setting one coefficient to zero. Interchanging the two matrices gives equality of the images.

## A family of saturated Hermite forms at every rank

Assume that the rows have pairwise disjoint supports. Require each row to have coprime entries and positive first nonzero entry, and order the rows by increasing pivot. All entries above a pivot vanish. Adding any integer combination of the later rows preserves primitivity, by using Bézout coefficients on the original support alone. Thus these are saturated Hermite forms by [Smyth's Proposition 15](https://arxiv.org/pdf/1606.04338#page=7).

Each parallel class of nonzero columns now corresponds to one row. The recovered ratios determine that row up to scaling. Primitivity and the positive pivot fix the scale. The pivot order fixes the order of the rows. In particular the row count is recovered even when it was not given. [`all_disjoint_forms`](Smyth/Disjoint.lean) proves injectivity, and [`Saturation.lean`](Smyth/Saturation.lean) proves the rank, Hermite and gcd properties.

## Limitation

The full question in three or more variables asks for a polynomial which also distinguishes higher-order relations. For example, these two saturated forms have identical pair data.

$$
\begin{pmatrix}1&0&1\\0&1&1\end{pmatrix},
\qquad
\begin{pmatrix}1&0&0\\0&1&0\\0&0&1\end{pmatrix}.
$$

Every pair of distinct columns in either matrix is linearly independent. The first matrix has a relation involving all three columns. [`example_collision`](Smyth/Saturation.lean) verifies equality of their measures for this particular family of polynomials. The example does not exclude a different separating polynomial.
