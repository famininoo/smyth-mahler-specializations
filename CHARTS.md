# A single Mahler measure on each chart and a cubic family for all ranks

Take $k$ variables. All polynomials in this note have integer coefficients, full-dimensional Newton polytope and no zeros on the unit torus. For an integer matrix $A$ with $k$ columns let $m_A(P)$ be the logarithmic Mahler measure of the monomial specialization of $P$ by $A$. We use the row conventions from [Smyth, Closed sets of Mahler measures, §3 and §9, Question 2](https://arxiv.org/pdf/1606.04338#page=12).

**Theorem 1.** Let $H$ be any nonnegative integral $k\times r$ matrix. One can choose a single polynomial $P_H$ such that if $A,B$ are full-row-rank saturated Hermite forms of sizes $r\times k,s\times k$, and if $AH$ is nonsingular and $BH$ has independent columns, then
$$
 m_A(P_H)=m_B(P_H)\quad\Longrightarrow\quad r=s,\ A=B.
$$
In particular this solves the separation problem on every individual coordinate chart of the Grassmannian, with one polynomial per chart and no bound on heights. Taking $H$ to be a coordinate selector also gives **one polynomial simultaneously separating every saturated Hermite form with any fixed pivot set**. The Lean statements are [in_chart](Smyth/Charts/Separation.lean) and [fixed_pivots](Smyth/Charts/Result.lean).

**Theorem 2.** For each $k\ge 1$ there is a list of
$$
 \frac{k^3+2k}{3}
$$
polynomials whose measures **jointly separate every saturated Hermite form in every rank**. Equality in every coordinate implies equality of the row counts and of the matrices themselves. The formal result is [joint](Smyth/Charts/Result.lean). This is an upper bound on the number needed. The unrestricted single-polynomial question for $k\ge4$ remains open in this argument.

## Chart construction

Write $h_1,\ldots,h_r$ for the columns of $H$ and $e_j$ for a coordinate vector. For each $j$ use the monomials with exponents $e_j,h_1,\ldots,h_r$. After substitution by $A$ their columns are $A_j,AH$. The kernel in $\mathbb Z^{r+1}$ has rank at most one because the last $r$ columns are independent. The same holds for $B$, including when $s>r$.

Use the finite family version of the [sparse Fourier argument](THREE.md) on these $k$ lists of monomials, together with the $k$ one-element lists $e_j$. Each list has its own signed-coordinate primes and all lists share a denominator schedule. For the first length $n$ at which any pair of corresponding integer relation lattices differs, at most $2\cdot 5^a$ differences of length at most $2n$ occur in a list of size $a$. Indeed distinct saturated lattices of rank at most one intersect trivially, so [packing modulo 5](Smyth/Spectral/Packing.lean) applies. Sum these bounds over the lists for the capacity parameter. The proof in [Multiple](Smyth/Charts/Multiple.lean) shows that the single sum of the measures recovers every component kernel. It is the measure of the [ordinary polynomial product](Smyth/Charts/Product.lean) obtained by substitution into the principal factors. The one-element lists ensure full dimension.

For completeness, suppose all $k$ component kernels for the lists of length $r+1$ are the same on $A$ and $B$. Put $D=\det(AH)\ne0$. By the adjugate identity there are integral vectors $z_j$ with
$$
 AH z_j=D A_j.
$$
The matching relations give $BH z_j=D B_j$. Hence for any integral $x$ both $Ax=0$ and $Bx=0$ are equivalent to $\sum_j x_j z_j=0$, by injectivity of the respective tested columns. See [Linear](Smyth/Charts/Linear.lean). [Uniqueness of the saturated Hermite form](Smyth/Local/Unique.lean) proves Theorem 1. For a coordinate selector at the pivots, the selected matrix is upper triangular with positive diagonal.

## A finite choice of frames

Use zero-based indices. For $0\le r<k$ and positive integers $t$ put
$$
 H_t(i,j)=t^i(i+1)^j,\qquad 0\le i<k,\quad 0\le j<r .
$$
For a saturated Hermite matrix with at least $r$ rows, select any $r$ distinct rows, calling the resulting $r\times k$ matrix $M$ and writing $a_i$ for its row pivots. The row multilinearity of the determinant gives
$$
 \det(MH_t)=
 \sum_{f\colon\{0,\dots,r-1\}\to\{0,\dots,k-1\}}
 t^{\sum_i f(i)}\bigg(\prod_i M_{i,f(i)}\bigg)
 \det\big[(f(i)+1)^j\big]_{i,j}.
$$
Every nonzero term uses an injective $f$ with $f(i)\ge a_i$. The unique smallest exponent occurs at $f=a$, where the Vandermonde determinant is nonzero. Dividing by $t^{\sum_i a_i}$ gives an integral polynomial with nonzero constant coefficient. Its degree is at most $r(k-r)$, since the largest sum of $r$ distinct indices from $0,\ldots,k-1$ exceeds the smallest by exactly this amount. See [Height](Smyth/Charts/Height.lean) and [Sweep](Smyth/Charts/Sweep.lean).

Given two forms with row counts $r\le s$, use the first $r$ rows of each. At most $2r(k-r)$ positive integers are excluded in total. One of
$$
 1,\ldots,2r(k-r)+1
$$
therefore puts both forms in the hypotheses of Theorem 1. When $r=k$ both forms have trivial kernel and are already equal. Taking the union of the lists over $0\le r<k$ proves Theorem 2, since $\sum_{r=0}^{k-1}(2r(k-r)+1)=(k^3+2k)/3$. The formal choice and count are in [Finite](Smyth/Charts/Finite.lean) and [Result](Smyth/Charts/Result.lean).

## Density-one consequence at any fixed rank

For fixed $k$ and $0<r<k$, take the first $r$ coordinate columns for $H$. The complement of this chart in the real Grassmannian is a proper determinantal subvariety and has invariant probability zero. The [equidistribution theorem of Horesh and Karasik](https://arxiv.org/pdf/2012.04508#page=4) therefore gives asymptotic proportion **one** for the forms in the chart, when ordered by Euclidean row-lattice covolume. Each primitive row lattice is counted once via its saturated Hermite form, and the orientation convention has no effect on the proportion. Thus a single polynomial separates an entire density-one subset for any fixed rank. The polynomial may depend on the rank. The analytic counting consequence uses that external theorem and is separate from the formal injectivity proof.
