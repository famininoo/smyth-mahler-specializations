# Three-variable separation of monomial specializations

The Lean statements are [three and smyth_question_2_of_three](Smyth/Spectral/Result.lean), with the arbitrary-dimensional extension in [four_ranks](Smyth/Spectral/Ranks.lean). This argument concerns [Question 2 in §9 of Chris Smyth, Closed sets of Mahler measures](https://arxiv.org/pdf/1606.04338#page=12). A polynomial of dimension $k$ is allowed to be reducible.

For an integer matrix $A$ with $k$ columns and $r$ rows let $m_A(P)$ denote the average of $\log |P|$ at the monomial substitution given by the columns of $A$, on the probability torus of rank $r$. Write $L_A=\{x\in\mathbb Z^k:Ax=0\}$. This lattice is saturated. The image torus, with its normalized measure, is determined by $L_A$, for instance by its Fourier coefficients. In particular $L_A=L_B$ implies $m_A(P)=m_B(P)$ when $P$ has no zeros on the torus.

**Theorem.** For each $k\ge 2$ there is a full-dimensional integer polynomial $P_k$ with no torus zeros and the following properties.

1. $L_A\subsetneq L_B$ implies $m_A(P_k)>m_B(P_k)$.
2. Distinct relation lattices with $L_A\cap L_B=0$ give different measures.
3. Distinct relation lattices of matrices both having rank at most one give different measures.
4. More generally, let $n$ be the smallest $\ell^1$ length of a vector in the symmetric difference. If at most $2\cdot 5^k$ elements of this difference have length $\le 2n$, the measures differ, whether or not there are any common relations. See [Data.sparse](Smyth/Spectral/Compare.lean).

Thus the **same polynomial** separates all saturated Hermite normal forms having rank $\le1$ or $\ge k-1$. Indeed, if one relation lattice has rank at most one, either the two lattices intersect trivially or saturation gives inclusion. The row space over $\mathbb Q$ is the orthogonal complement of the rational relation space. Distinct saturated Hermite forms of full row rank have different rational row spaces by [Smyth, §3](https://arxiv.org/pdf/1606.04338#page=7).

**In particular this resolves the full three-variable case of Question 2.** For $k\ge4$ the argument does not cover every pair of forms. An unresolved comparison must involve at least one rank between $2$ and $k-2$ and two incomparable kernels with nontrivial intersection.

## Construction

Choose distinct primes $p_{i,+},p_{i,-}$ for $1\le i\le k$. For a signed vector $v\in\mathbb Z^k$ put
$$
 d(v)=\sum_i|v_i|,\quad w(v)=\prod_i p_{i,\operatorname{sign}(v_i)}^{|v_i|}.
$$
Either sign is used for a zero coordinate. The map $v\mapsto w(v)$ is injective. Choose
$$
 K=2\cdot 5^k,\qquad T=(K+1)^2,\qquad B=T^2+T+1,\qquad b_t=B+t\quad (0\le t<T).
$$
All ratios $b_t/b_s$ with $s\ne t$ are distinct as ordered pairs vary. In fact after cross multiplication the difference of the constant terms $ts'-t's$ has absolute value below $B$. Both the coefficients of $B$ and the constant terms must agree, so the unordered pairs $\{t,s'\}$ and $\{t',s\}$ agree, with multiplicities.

Put $H=(K+2)(B+T)$, $D=4(B+T)H$, $q_t=D b_t$, $Q=DB$. Reserve one more prime $p_*$ distinct from all of these. Take a positive multiple $N$ of $p_*$ sufficiently large in terms only of these constants and the $p_{i,\pm}$. The first product consists of the Laurent factors
$$
 U_{t,\sigma}=N^{q_t}-\sum_i p_{i,\sigma_i}^t X_i^{\sigma_i}
 \qquad (0\le t<T,\quad \sigma\in\{\pm1\}^k).
$$
Next choose a separate prime $\ell_{ij\epsilon}$ for every ordered pair, including the diagonal, and every sign $\epsilon\in\{+1,-1\}$. Choose all of these larger than the coefficient $\ell^1$ norm of the first product. This ensures that every nonzero coefficient of every one-variable specialization of the first product is prime to the chosen primes. The second product consists of the factors
$$
 V_{ij\epsilon}=\ell N^{2Q}-X_i-\ell X_j^\epsilon,\qquad \ell=\ell_{ij\epsilon}.
$$
Clear negative exponents from the product by a monomial. All constants strictly dominate the sum of the other coefficients in absolute value. The positive diagonal factors alone give the product positive width along each coordinate axis, since neither end of a polynomial along a fixed coordinate can cancel when multiplied by a nonconstant univariate factor with nonzero constant term. Equivalently, take the Minkowski sum of the Newton polytopes. This proves the dimension and nonvanishing assertions.

## Positive Fourier coefficients

Expand $\log|C-Z|=\log C-\operatorname{Re}\sum_{d\ge1}(Z/C)^d/d$. All the series are absolutely uniformly convergent. The average of the real part of a character with exponent $v$ is the indicator of $v\in L_A$. In $\sum_{t,\sigma}\log|U_{t,\sigma}|$, the magnitude of the negative contribution corresponding to $v\ne0$ at time $t$ is
$$
 f_t(v)=\frac{a(v)}{d(v)}\,w(v)^t N^{-q_t d(v)},\qquad
 a(v)=2^{\#\{i:v_i=0\}}\frac{d(v)!}{\prod_i |v_i|!}\in\mathbb Z_{>0}.
$$
Every $v\ne0$ occurs. For the second product the contribution at degree $d$ has $d(v)\le d$ and nonnegative magnitude. The constant character, if present, makes identical contributions for both matrices. This proves strict monotonicity for comparable lattices.

## Separation when the intersection is trivial

Suppose $L_A\ne L_B$ and $L_A\cap L_B=0$. Let $n\ge1$ be the shortest length $d(v)$ of a nonzero vector in the union. There are at most $K$ such vectors of length at most $2n$. Indeed two vectors in the same lattice of length at most $2n$ which coincide coordinatewise modulo 5 have difference five times a lattice vector of length at most $4n/5$, hence are equal. Write $S$ for these nonzero short vectors. Give a vector sign $\eta(v)=1$ in $L_A$ and $-1$ in $L_B$.

If the two measures were equal, then for a constant $C$ independent of $n,N,A,B$ and the auxiliary primes $\ell$ we would have
$$
 \left|\sum_{t<T}\sum_{v\in S}\eta(v) f_t(v)\right|
 \le C^n N^{-2Qn}.
$$
For example take $W\ge2$ bounding all $\sum_i p_{i,\sigma_i}^t$. In a $U$ factor the terms with $d>2n$ have total absolute value at most $2(W N^{-Q})^{2n+1}$ for $N^Q\ge 2W$. In a $V$ factor all terms with $d<n$ cancel, and the rest have total absolute value at most $2(2N^{-2Q})^n$. Account for both matrices and the fixed number of factors by enlarging $C$. This explains why the size of the auxiliary primes can be chosen after $N$.

**Exact truncation.** If an integer $E\ge0$ satisfies $E+n\le 2Qn$ and every short exponent $q_s d(v)$ is either $\le E$ or $\ge E+n$, the sum over the terms with exponent $\le E$ is exactly zero. Indeed the remaining short terms have total absolute value at most $C_1^n N^{-E-n}$ with $C_1$ fixed, since at any one degree their numerator mass is at most $T2^k W^{2n}$. Multiply by $N^E\prod_{v\in S}d(v)$ to obtain an integer bounded in absolute value by
$$
 (2n)^K (C^n+C_1^n)N^{-n}.
$$
As $2n\le 2^n$, any $N>2^K(C+C_1)$ suffices, with the earlier bounds still imposed.

**Choice of a common window.** Some integer $0\le h\le K$ satisfies
$$
 D(d(v)-n)\le hn\quad\text{or}\quad D(d(v)-n)\ge(h+1)n
 \qquad(v\in S)
$$
by the pigeonhole principle. Let $S_0$ consist of the vectors satisfying the first inequality. It contains a shortest vector.

Call a time $t$ bad if $|q_s d(v)-q_t n|\le Hn$ for some $s\ne t$ and $v\in S$. For fixed $v$ there is at most one such ordered pair $(t,s)$. Two pairs would imply
$$
 D|b_t b_{s'}-b_{t'}b_s|n\le (b_s+b_{s'})Hn<Dn
$$
and hence coincide by the distinct ratio property. There are at most $K$ bad times. Among the $K+1$ disjoint blocks of $K+1$ consecutive times, one block is entirely good.

At any good $t$ apply exact truncation first at $E=q_t n-n$, then at $E=q_t n+b_t h n$. The inequalities above give the required gaps in both cases. In particular $b_t h+1\le H\le D$ and $b_t+1\le2B$, so the second $E+n$ is at most $2Qn$. Also $b_t h+1\le H$ ensures that any other time contributing above $q_t n+Hn$ lies beyond that second gap. Subtract the two vanishing sums to obtain
$$
 0=\sum_{v\in S_0}\frac{\eta(v)a(v)}{d(v)N^{Qd(v)}}
   \left(\frac{w(v)}{N^{D d(v)}}\right)^t .
$$
The positive bases are distinct. Equality would first give equal lengths by comparing $p_*$-adic valuations, then equal vectors by prime factorization. On a block of $K+1$ consecutive times, Vandermonde invertibility forces all coefficients to be zero. This contradicts the presence of a shortest vector.

## Rank one and the auxiliary factors

For a rank-one substitution the columns can be parametrized by a row $u\in\mathbb Z^k$ on the circle. A nonzero row of the original matrix suffices, by rational proportionality and invariance of Haar probability. A zero row gives the rank-zero substitution. Fix one detector prime $\ell$. Call a nonzero complex number an $\ell$-unit here if both it and its inverse are algebraic integers after multiplication by positive integers coprime to $\ell$. These units are closed under product and taking positive powers. A positive rational $\ell$-unit has ordinary $\ell$-adic valuation zero.

The multiplicative measure of the first product on a row is an $\ell$-unit. Clear Laurent powers and remove any common power of the variable. The leading and constant coefficients are nonzero integers of absolute value $<\ell$. Each root times the leading coefficient is integral, as is its inverse times the constant coefficient. This remains true for absolute values by squaring and taking complex conjugates. The assertion follows from the product formula for the one-variable Mahler measure, including constant polynomials.

In a $V$ factor write $p=\ell_{ij\epsilon}$, $x=u_i$, $y=\epsilon u_j$. If $xy\ge0$ the measure is a positive integer by the disk mean value formula. Otherwise put $a=|x|$, $b=|y|$, $d=a+b$, and $C=pN^{2Q}$. The measure is that of $Z^d-CZ^b+p$. Exactly $b$ roots are inside the unit circle by domination on the circle. Each root $z$ has $z^d/p=(C/p)z^b-1$ integral, and the product over the roots is a unit. Thus the $d$-th power of the measure divided by $p^a$ is an algebraic unit, as in [the two-variable calculation](PROOF.md).

Equality of measures implies equality of the fractional parts of the rates at every assigned prime. Indeed raise both sides to a common multiple of all the $d$ above and cancel the $\ell$-units. The remaining rational quotient has valuation zero at $\ell$. At the assigned prime for $(i,j,\epsilon)$ the fractional part equals $|u_i|/(|u_i|+|u_j|)$ when $\epsilon u_i u_j<0$ and zero otherwise. The diagonal negative test recovers the support. All signed ratios then follow from the cross tests. The rows are rationally proportional whenever nonzero and have the same kernel. This proves the rank-one assertion.

## Uniform constants and formal dependencies

An explicit sufficient choice is available in [Construction](Smyth/Spectral/Construction.lean). Take $W\ge2$ as above, and put
$$
 J = 4T\,2^k W^2 + 16k^2 + TK\,2^k((k+1)W)^2.
$$
It suffices that $N\ge 2W$ and $N>2^K(2J)$, with $p_*\mid N$. In [MainBound](Smyth/Spectral/MainBound.lean) and [Secondary](Smyth/Spectral/Secondary.lean) the two tail bounds after multiplication by $N^{2Qn}$ are at most the $n$-th powers of the first and second summands respectively. [Sizes](Smyth/Spectral/Sizes.lean) bounds the sum of the short-term absolute masses before division by powers of $N$ by the $n$-th power of the third summand. Both estimates are bounded by $J^n$. The exact truncation argument is formalized in [Cut](Smyth/Spectral/Cut.lean), the scale selection in [Window](Smyth/Spectral/Window.lean), and the moment argument in [Decode](Smyth/Spectral/Decode.lean).

The proof of assertion 4 is the same argument with $S$ defined using the symmetric difference throughout. Every lower-degree term is identical for both substitutions and cancels before the estimates. This uses only the assumed cardinality bound, in place of [packing modulo 5](Smyth/Spectral/Packing.lean).

The [prime comparison](Smyth/Local/Auxiliary.lean) and [SHNF uniqueness](Smyth/Local/Unique.lean) are both formalized. In [SHNF](Smyth/Local/Saturated.lean), saturation means that every integer point in the real row space belongs to the lattice of integer row combinations. The construction uses the actual torus integral, see [matrixMeasure](Smyth/MatrixIntegral.lean). The proof requires neither an unproved transcendence assertion nor any bound on the matrix entries.
