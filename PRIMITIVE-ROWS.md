# Separating primitive rows in any number of variables

**Theorem.** For every $k\ge1$ there is an ordinary integer polynomial $P$ in $k$ variables, whose exponent polytope has dimension $k$ and which never vanishes on the unit torus, such that the following numbers are pairwise distinct.

* The logarithm of $|P(1,\ldots,1)|$.
* The logarithmic Mahler measures of $P(z^{u_1},\ldots,z^{u_k})$ as $u$ ranges over all primitive integer rows whose first nonzero entry is positive.

Thus one polynomial simultaneously separates the rank-zero and rank-one saturated Hermite normal forms with any fixed number of columns. For $k=2$ a separate smaller polynomial also separates the identity, as proved in [the two-variable result](PROOF.md).

The formal statement [`Smyth.Many.ranks_zero_one`](Smyth/Canonical.lean) uses the gcd of the absolute values of the coordinates. The proof also verifies the equivalent Bézout condition. The zero row in the formal statement represents the empty matrix, since every monomial on that row takes value one.

## Construction

Assign distinct prime numbers $p_{ij\epsilon}$ to all ordered pairs $1\le i,j\le k$ and signs $\epsilon\in\{1,-1\}$. Include $i=j$. For $p=p_{ij\epsilon}$ take the following factor.

$$
\begin{cases}
2p-X_i-pX_j & \epsilon=1,\\
(2p-X_i)X_j-p & \epsilon=-1.
\end{cases}
$$

Let $P$ be the product of all $2k^2$ factors. On the unit torus the modulus of each factor is $|2p-X_i-pX_j^\epsilon|$, which is at least $p-1>0$.

For every $i$ the positive-sign diagonal factor is $2p-(p+1)X_i$. In the nonzero product of all the other factors, choose a line parallel to the $i$-th axis that meets the support. Hold all exponents except the $i$-th fixed. The lowest exponent on this line survives after multiplication, and the highest exponent increased by one survives as well. Their difference is a nonzero multiple of the $i$-th basis vector. This proves full dimension. See [`Support.lean`](Smyth/Support.lean).

## Reading the row

For each prime $q$ use the rational invariant $\nu_q$ from [the unit argument](PROOF.md#3-recovering-a-direction). In a factor indexed by $(i,j,\epsilon)$ put $a=u_i$ and $b=\epsilon u_j$. For $ab\ge0$, after possibly reversing the parameter, the exponents are nonnegative. By the mean value property the multiplicative measure is a positive integer. Its rate is integral for every $q$.

For $ab<0$ the multiplicative measure is that of the trinomial

$$
Z^{|a|+|b|}-2pZ^{|b|}+p.
$$

The normalized power of its measure from the trinomial argument is an algebraic unit. Hence this factor contributes $|a|/(|a|+|b|)$ to $\nu_p$ and zero to every $\nu_q$ with $q\ne p$. These facts are proved in [`Weights.lean`](Smyth/Weights.lean).

Rates add under multiplication. The primes are distinct, so the fractional part of $\nu_{p_{ij\epsilon}}(M(P_u))$ is exactly

$$
\begin{cases}
|u_i|/(|u_i|+|u_j|) & \epsilon u_i u_j<0,\\
0 & \epsilon u_i u_j\ge0.
\end{cases}
$$

With $i=j$ and $\epsilon=-1$ this is $1/2$ for nonzero coordinates and zero for zero coordinates. Thus the support of the row is recovered, including the possibility of empty support. For any two nonzero coordinates, the sign which gives a nonzero fractional part reveals their relative sign, and the fractional part gives the ratio of their absolute values. A nonzero row is therefore recovered up to rational scaling. Primitivity and the positive sign of the first nonzero coordinate make the scaling unique. The recovery argument is implemented in [`Recover.lean`](Smyth/Recover.lean) and [`Marker.lean`](Smyth/Marker.lean).
