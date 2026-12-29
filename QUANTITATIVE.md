# Quantitative separation at every rank

This result uses the principal product from [the three-variable argument](THREE.md) with an adjustable number of factors. The auxiliary prime detectors are unnecessary for the present comparison. In particular, the phenomenon is visible directly in the Fourier expansion.

Let $A,B$ be integer matrices with $k$ columns and arbitrary row counts. Write $L_A,L_B$ for their integer relation lattices in $\mathbb Z^k$. Suppose they differ and put
$$
 n=\min\{\|v\|_1:v\in L_A\mathbin{\triangle} L_B\}.
$$
The smallest nonzero length in their common lattice $L_A\cap L_B$ is denoted by $\mu$, with $\mu=\infty$ for trivial intersection.

**Theorem.** For every $k\ge1$ and every fixed positive integer $R$ there are a full-dimensional ordinary integer polynomial $P$ with no zeros on the torus and two constants $0<\alpha<\beta<1$ such that
$$
 n\le R\mu\quad\Longrightarrow\quad
 \alpha^n<|m_A(P)-m_B(P)|\le\beta^n .
$$

The same polynomial and constants work for all pairs satisfying the indicated ratio condition. There is no restriction on either rank, on the height of any matrix entry, or on the number of common relations. The [formal theorem](Smyth/Quantitative/Result.lean) takes $n$ as an argument satisfying the minimum condition. Its SHNF consequence uses [uniqueness](Smyth/Local/Unique.lean).

## Proof

A nonzero vector in either lattice has length at least $n/R$. Indeed, if it occurs in just one lattice, its length is at least $n$. Within each lattice, reduction modulo $4R+1$ is injective on vectors of length at most $2n$. Equal residues would imply that the difference divided by $4R+1$ is an integer vector in the lattice of length at most $4n/(4R+1)<n/R$. The packing bound on short differences is therefore $K=2(4R+1)^k$. See [Proportion](Smyth/Quantitative/Proportion.lean).

Build the principal product with this $K$. Write $W,T,Q$ as in the three-variable construction. Put
$$
 E=4T\,2^k W^2+TK\,2^k((k+1)W)^2+1 .
$$
Choose $N$ divisible by the additional reserved prime, with $N\ge2W$ and $N>2^{K+1}E$. The polynomial has no torus zeros, and the factor $N^Q-\sum_i X_i$ ensures full dimension. The [width proof](Smyth/Quantitative/Width.lean) takes a monomial line minimizing the total degree in all coordinates other than the one under consideration.

The selected short terms have total absolute value before the powers of $N$ at most $(TK\,2^k((k+1)W)^2)^n$, and all are multiplied by at most $N^{-Qn}$. The residual is at most $(4T\,2^k W^2)^n N^{-2Qn}$. Hence $\beta=E/N^Q$ works.

If the difference were at most $N^{-2Qn}$ in absolute value, it could be absorbed in the residual by the extra $1$ in $E$. The same integer truncation and simultaneous moment argument would force every coefficient at length $n$ to vanish. At least one such coefficient is nonzero, giving the lower bound with $\alpha=N^{-2Q}$. See [Separation](Smyth/Quantitative/Separation.lean).

The order of the quantifiers is important. The polynomial depends on the chosen bound $R$. Pairs whose common lattice has vectors arbitrarily short compared with the first difference require an additional argument for an unrestricted result.
