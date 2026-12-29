# Simultaneous separation in every rank with short common relations

For matrices $A,B$ with $k$ columns write $L_A,L_B$ for their integer kernels, $I=L_A\cap L_B$, and $d$ for the smallest $\ell^1$ length of an element of the symmetric difference when the kernels differ.

**Theorem.** Fix $k\ge2$ and an integer $R\ge1$. There is a full-dimensional integer polynomial $P$ with no torus zeros and a constant $0<\alpha<1$ with the following property. Suppose $L_A\ne L_B$ and
$$
 \{v\in I:R\|v\|_1<d\}
 \subseteq\operatorname{span}_{\mathbb Q}\{w\in I\mid \|w\|_1\le R\}.
 \tag{1}
$$
Then
$$
 |m_A(P)-m_B(P)|>\alpha^d.
$$

In [all_spans](Smyth/Weighted/Span.lean), (1) is expressed by using every integral linear functional $f$. If $f$ is nonzero on a vector in the left side it must be nonzero on at least one of the short vectors on the right. Rational linear algebra, followed by clearing denominators, gives the equivalence.

The [bounded_shapes theorem](Smyth/Weighted/Uniform.lean) proves simultaneous injectivity on all saturated Hermite forms whose relation lattices have last successive minimum at most $R$ times the first, in the $\ell^1$ ball. Here the zero lattice is allowed. Indeed, if $u$ is any common nonzero vector and $x\in L_A\setminus L_B$, one of the vectors spanning $L_A$ at length at most $R\|u\|_1$ must lie outside $L_B$. Thus $d\le R\|u\|_1$. The same proof works interchanging the two lattices.

The theorem also separates all pairs whose common lattice is rationally spanned by vectors of length at most $R$, regardless of the size of $d$. In particular, given any finite list of possible common lattices, one polynomial works for every pair having an intersection on that list.

## Proof

Take the coordinate projections indexed by subsets $J\subseteq\{1,\ldots,k\}$. View vectors on $J$ as vectors supported there by extension by zero. Put $I_J=I\cap\mathbb Z^J$. There is a bound $R'$ in terms only of $k,R$ such that for each $J$ either

* $I_J$ contains a nonzero vector of length at most $R'$, or
* every nonzero vector in $I_J$ has length at least $d/R'$.

To see this, take any nonzero $x\in I_J$ with $R\|x\|_1<d$. Choose a coordinate functional $f$ nonzero on $x$. By (1) one can find a vector $y\in I$ of length at most $R$ with $f(y)\ne0$. To force $y$ to vanish outside $J$, use induction on a set $S$ of forbidden indices, and require the inductive assertion for every integral functional nonzero on $x$. For an extra index $i$ with $y_i\ne0$, apply the current assertion to $g(z)=y_i f(z)-f(y) z_i$. This is nonzero at $x$. The resulting $z$ gives $y_i z-z_i y$ vanishing on $S\cup\{i\}$, with $f$ nonzero there. The new length bound is twice the square of the old one. Hence $R'=h_k$, where $h_0=R+1$ and $h_{j+1}=2h_j^2$, works. See [allow_span](Smyth/Weighted/Span.lean).

Set $L=4R'+1$, $m_J=L^{|J|}$. For each $J$ use the principal product of the [three-variable argument](THREE.md) on just the variables indexed by $J$, with $N$ replaced by $N^{m_J}$. Use one common exponent schedule, distinct primes for all signed coordinates in all subsets, and one reserved prime dividing $N$. Multiply all these polynomials. Each factor is nonvanishing on the torus. The singleton subsets give positive width on each axis. See [Polynomial](Smyth/Weighted/Polynomial.lean).

Let $n$ be the smallest weighted length $m_J\|v\|_1$ of any difference $v$ supported on $J$. Thus $n\le L^k d$. Retain only terms with $m_J\|v\|_1\le 2n$.

**Eliminating a short common vector.** Suppose $y\in I_J$ has $0<\|y\|_1\le R'$. If $v$ were a retained term, take $i$ with $y_i\ne0$. The vector $y_i v-v_i y$ is again a difference and is supported on $J\setminus\{i\}$. Its weighted length is at most
$$
 \frac{m_J}{L}\,2\|y\|_1\|v\|_1 \le \frac{4R'}L n<n,
$$
a contradiction. Thus this subset contributes nothing to the retained terms. See [no_terms](Smyth/Weighted/Eliminate.lean).

In each remaining subset, nonzero common vectors have weighted length at least $d/R'\ge n/(L^k R')$. All noncommon ones have weighted length at least $n$. By the [residue argument](QUANTITATIVE.md) at most $2(4L^kR'+1)^{|J|}$ terms remain in this subset. Sum this bound over $J$ to obtain the common schedule parameter $K$.

The Fourier coefficient for each term uses denominator $\|v\|_1$. Multiplying numerator and denominator by $m_J$ puts it in the standard form with degree $m_J\|v\|_1$. [Approx](Smyth/Weighted/Approx.lean) gives a uniform tail estimate by stopping each Taylor expansion at degree $\lfloor 2n/m_J\rfloor$. Distinct signed-coordinate primes ensure that every retained base is different even across different subsets. The same [moment argument](Smyth/Weighted/Merge.lean) gives
$$
 |m_A(P)-m_B(P)|>N^{-2Qn}\ge N^{-2QL^k d}.
$$
One can take $\alpha=N^{-2QL^k}$. The [weighted theorem](Smyth/Weighted/Result.lean) uses just the displayed alternatives for the coordinate sections, which also make sense independently of the sufficient condition (1).

## Consequence for large subfamilies, using an external counting theorem

For every fixed $k$ and $\epsilon>0$ there is **one** such polynomial and **one** subfamily of saturated Hermite forms on which it is injective, with lower asymptotic proportion at least $1-\epsilon$ in each rank separately. Height here is the Euclidean covolume of the primitive row lattice. This is a paper corollary of the formalized bounded-shape result using [Horesh and Karasik, Theorem 1.1](https://arxiv.org/pdf/2012.04508#page=4). The external equidistribution theorem and this asymptotic corollary were not formalized in this project.

Indeed, the relation lattice is the integral orthogonal lattice to the primitive row lattice. For a fixed nontrivial rank, as the covolume cutoff tends to infinity its shape is equidistributed for a probability measure. Choose a compact region of shape space of mass greater than $1-\epsilon$ with controlled boundary, for example a finite union of compact coordinate regions in orbifold charts. On that region the ratio of the last and first Euclidean successive minima is bounded by compactness. The $\ell^1$ ratio is at most $\sqrt{k}$ times the Euclidean ratio. Take a common integer $R$ large enough for all the finitely many ranks and include the unique empty and identity forms. The common polynomial for that $R$ separates **every pair** in this entire subfamily, even across different heights and ranks.

The quantifier on $\epsilon$ matters. The polynomial may depend on the chosen proportion. The argument leaves open a uniform separator for all forms when $k\ge4$.
