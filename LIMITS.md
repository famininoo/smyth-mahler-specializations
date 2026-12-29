# True limits of Mahler measures of monomial substitutions

[Question 1 in §9 of Chris Smyth's paper](https://arxiv.org/pdf/1606.04338#page=12) asks which points of a specialization set are true limits. We give a rank bound, an exact test using one-row substitutions, and a construction attaining the bound at every stage. The proof works with integral polynomials and permits zeros on the torus.

## A finite number of derived sets

Let $P$ be an integer polynomial in $k$ variables. For a matrix $A$ with $k$ columns write $m_A$ for the logarithmic Mahler measure of its monomial substitution and $K_A$ for the kernel on $\mathbb Z^k$. Include every finite row count, including zero. Put
$$
 M_j(P)=\{m_A:\operatorname{rank}A\ge j,\ P_A\text{ does not vanish identically}\}.
$$
An identically zero substitution is excluded even though Lean totalizes the logarithm at zero. [The test for this exclusion](Smyth/Limits/Proper.lean) groups the original coefficients after colliding exponents are identified. Multiplication by a monomial does not affect the absolute values on the torus, so the ordinary-polynomial statements also apply to an integral Laurent polynomial after clearing negative exponents.

Write $D(S)$ for the set of accumulation points of $S$. The theorems hold for every $P$ as above.

* Every $M_j(P)$ is closed.
* For every $j\ge1$, $D^j(M_0(P))\subseteq M_{j+1}(P)$. In particular $D^k(M_0(P))=\varnothing$ for $k\ge1$. The penultimate derived set for $k\ge2$ is contained in the singleton consisting of the original measure, when $P\ne0$.
* A real number $y$ belongs to $D(M_0(P))$ exactly when some **fixed** substitution $A$ of rank at least two has $m_A=y$ and passes the following test for every $N$. There must be a single integer row $b$ with $m_b\ne y$, satisfying **all** relations of $A$ and no additional relations of $\ell^1$ length at most $N$. Both substitutions must be nonzero. The required row may vary with $N$.

See [genuine_closed, genuine_upper and genuine_height](Smyth/Limits/Proper.lean) and [true_iff](Smyth/Limits/Question.lean). The test still quantifies over all cutoffs and uses exact inequality of measures. Deciding all such inequalities algorithmically is a separate problem.

## Sharpness and the three-variable case

For every $k\ge2$ the [polynomial family used for separation](THREE.md) satisfies
$$
 D^j(M_0(P))=M_{j+1}(P)\quad (j\ge1),\qquad
 D^{k-1}(M_0(P))=\{m(P)\}.
$$
Its entire set of values is well ordered by the ordinary order on the real numbers. When $k=3$, for this particular polynomial and **each** matrix $A$, the value $m_A$ belongs to $D^j(M_0(P))$ if and only if $\operatorname{rank} A\ge j+1$ for $j\ge1$. This uses separation of arbitrary three-column matrices up to equality of relation kernels. In higher dimensions equality of the sets of values does not assert that ranks are recoverable from individual values.

The formal entry points are [sharp and three_pointwise](Smyth/Limits/Question.lean). The well-order argument is in [Derived](Smyth/Limits/Derived.lean).

## Why the analytic approximation is uniform

Smyth proved closedness of the original set. The connection to [Boyd–Lawton limits and their quantitative generalizations](https://arxiv.org/abs/2203.12259) is through agreement on short relations. We give a direct uniform argument for **two** arbitrary substitutions. For each $\varepsilon>0$ there is a bound $N$ depending only on $P,\varepsilon$ such that $|m_A-m_B|<\varepsilon$ if the kernels agree through length $N$. See [uniform_length and lawton](Smyth/Limits/Uniform.lean). The proof includes absolute integrability.

To see how a bound survives torus zeros, consider a sum $f$ of at most $d$ distinct characters of a probability torus, with one coefficient of modulus at least one. Set $a_0=1$, $a_{d+1}=2a_d+1$. For every positive integer $N$ one has
$$
 \mu\{|f|<(2N)^{-a_d}\}\le d/N.
$$
Choose the large frequency $v$ and another frequency $w$. Select $N$ translations $y_i$ on which the character of $v-w$ has real parts $i/N$, $0\le i<N$. This is possible because each nonconstant character maps onto the circle. For two different translations form
$$
 N\big(\chi_w(y_j)f(x+y_i)-\chi_w(y_i)f(x+y_j)\big).
$$
Frequency $w$ cancels. The coefficient at $v$ still has modulus at least one. The intersection of the two translated small-value sets therefore has measure at most $(d-1)/N^2$ by induction. Removing pairwise overlaps leaves disjoint sets of total measure at most one, giving the claim. See [Overlaps](Smyth/Limits/Overlaps.lean) and [Concentration](Smyth/Limits/Concentration.lean).

For an integer polynomial, grouping terms after any monomial substitution leaves either a nonzero integer coefficient or the zero polynomial. For $N=2^j$, $r_j=(2N)^{-a_d}$ replace $\log t$ by
$$
 \log(\max(t,r_j))\min(1,t/r_j).
$$
It is continuous at zero, vanishes there and agrees with the logarithm for $t\ge r_j$. Consecutive cutoffs differ in $L^1$ by at most $O_d((j+1)2^{-j})$, a summable bound uniform in the matrix. Their series of increments telescopes pointwise, including at zero with the formal convention. See [Integral](Smyth/Limits/Integral.lean). For each continuous cutoff use [uniform approximation by characters](Smyth/Limits/Approximate.lean). The integral of a character is exactly its kernel membership bit.

## Why the rank rises

Pointwise limits of relation tests give saturated lattices. Each such lattice $K$ is a kernel, by choosing coordinates on the finite free quotient $\mathbb Z^k/K$. On taking an ultralimit, finite generation of $K$ gives eventual inclusion of the **whole** lattice $K$ in the kernels under consideration. A sequence with measures different from the limit therefore has strictly larger kernels, hence strictly smaller ranks. Rank zero itself contributes only a single point. These steps are in [Lattices](Smyth/Limits/Lattices.lean) and [Compact](Smyth/Limits/Compact.lean).

Conversely, for quotient rank $r\ge2$ use the maps from $\mathbb Z^r$ onto $\mathbb Z^{r-1}$ with coordinates $x_{j+1}+N x_0$. Their kernels strictly increase the original kernel and preserve any prescribed finite list of relations and nonrelations for all sufficiently large $N$. This is [Compression](Smyth/Limits/Compression.lean). Iterating while preserving an open inequality gives the [one-row criterion](Smyth/Limits/Witness.lean). In the separating family the measure strictly decreases at every strict kernel enlargement. This proves sharpness and rules out infinite decreasing sequences of values.
