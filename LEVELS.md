# Reading every integer relation in k−1 scalar measurements

**Theorem.** For every $k\ge2$ there are $k-1$ ordinary integer polynomials $F_2,\ldots,F_k$ of full exponent dimension and without zeros on the unit torus. For any two integer matrices $A,B$ with $k$ columns and any $2\le d\le k$, the following are equivalent.

1. Their logarithmic Mahler measures agree for $F_2,\ldots,F_d$.
2. They have the same integer column relations on every set of at most $d$ coordinates.

Taking $d=k$ recovers the entire integer relation lattice. In [Smyth's Question 2, §9](https://arxiv.org/pdf/1606.04338#page=12) this gives a vector of $k-1$ measurements separating **all** saturated Hermite forms. If the smaller row count is at most $m\ge1$, the first $m$ measurements suffice whenever $m\le k-1$. In particular two measurements separate every form of rank at most two from every other form, independently of the ambient dimension.

See [the prefix equivalence](Smyth/Levels/Sequence.lean), [rank recovery](Smyth/Levels/Rank.lean) and [the final Lean statements](Smyth/Levels/Result.lean). These bounds concern simultaneous measurements. The single-measure case for all ranks has separate proofs for $k=2$ and $k=3$.

## Proof

Write $L_A=\{x\in\mathbb Z^k:Ax=0\}$, and similarly $L_B$. For a coordinate set $S$ write $L_{A,S}=L_A\cap\mathbb Z^S$, using extension by zero. Each section is saturated.

Use the [binary product](PAIR-RELATIONS.md) for $F_2$. Its equality criterion is exactly agreement on every relation with support size at most two.

Suppose all relations on at most $d-1$ coordinates already agree. For every $S$ with at most $d$ elements, the two sections $L_{A,S},L_{B,S}$ are **equal or intersect trivially**. Indeed, if $y\ne0$ is a common relation there, choose $i$ with $y_i\ne0$. For any $x$ supported on $S$ the vector
$$
 z=y_i x-x_i y
$$
is supported on $S\setminus\{i\}$. Since $Az=y_i Ax$ and $Bz=y_i Bx$, the equivalence for $z$ implies the equivalence for $x$. This gives the key [one-coordinate elimination lemma](Smyth/Levels/Lower.lean).

Build $F_d$ as the product of [principal Fourier factors](THREE.md) on all subsets of size at most $d$, using distinct primes for all signed coordinates in all subsets. Keep one additional prime dividing the common denominator. All factors use a common time schedule with capacity
$$
 K=\sum_{|S|\le d} 2\cdot5^{|S|}.
$$
An empty subset contributes only constants. The singleton subsets ensure full dimension. Each component is evaluated on its original coordinates, as formalized in [Project](Smyth/Levels/Project.lean).

To see why one sum of their measures suffices, suppose some section differs and let $n$ be the least length of a difference on any of these subsets. Equal sections contribute nothing to the difference of the measures. In every unequal section the intersection is trivial, so [packing modulo five](Smyth/Spectral/Packing.lean) bounds the total number of differences of length at most $2n$ by $K$. The distinct signed-coordinate primes prevent coincidences of the encoded bases even between subsets. The [finite-family decoder](Smyth/Weighted/Merge.lean) yields a nonzero difference of the two sums. This proves the inductive step. Conversely equality of all the sections implies equality component by component, by the Fourier expansion.

Finally, an $r$-row saturated Hermite form has $r$ independent pivot columns. The relations supported on these columns and each individual extra column give the rational coordinates of every column in this basis. If the other matrix agrees on supports of size at most $r+1$, its corresponding pivot columns are also independent, and all the same coordinate identities hold. Hence the matrices have identical integer kernels. [Uniqueness of the saturated Hermite form](Smyth/Local/Unique.lean) gives equal row counts and equal matrices.

The separate [chart argument](CHARTS.md) still supplies a single polynomial on each fixed chart. The support-size construction here improves the cubic upper bound for the unrestricted vector problem and gives the additional interpretation of each prefix.
