# Accumulation with a bounded coefficient length

Use logarithmic measures throughout. Let $M(P)$ be the set of values of all nonzero integral monomial specializations of $P$. Let $\mathcal M_B$ range over all integer polynomials in all numbers of variables with sum of absolute coefficient values at most $B$. These are the bounded-length sets of [Smyth, Theorem 3](https://arxiv.org/pdf/1606.04338#page=3). As in the original question, omit identically zero specializations.

We use $D$ for passing to the set of limit points, and $D^0$ for the identity.

## Statements

For every integer $k\ge2$ the polynomial
$$
 P_k=k-X_1-\cdots-X_k
$$
satisfies
$$
 D^{k-1}M(P_k)=\{\log k\},\qquad D^k M(P_k)=\varnothing .
$$
This is [linear_height](Smyth/Length/Chain.lean). All coefficients and the number of monomials are explicit. The zero at the identity requires an argument at the boundary of the logarithmic expansion.

For integer $B\ge2$ we have
$$
 D^{B-1}\mathcal M_B=\varnothing,\qquad
 \log k\in D^{k-1}\mathcal M_B\quad(2\le k,\ 2k\le B).
$$
Consequently the least number of derivatives needed to reach the empty set is between $\lfloor B/2\rfloor$ and $B-1$. Moreover for $B\ge3$,
$$
 D^{B-2}\mathcal M_B\ \subseteq\
 \{m(1+X_1+\cdots+X_{B-1})\}.
$$
See [Height](Smyth/Length/Height.lean) and [Top](Smyth/Length/Top.lean). We have not proved that this last singleton is always attained.

The Lean definition of the budget allows first choosing a polynomial of length at most $B$ and then making a monomial substitution. This gives the same set. A substitution groups coefficients and cannot increase their total absolute value. Multiplying by a monomial clears Laurent exponents and preserves every modulus on the torus.

## Why $\log k$ survives

Let $A$ have $k$ columns, $K_A$ be its relation kernel and $G_A=\sum_i\chi_{A_i}$ the sum of the associated characters. For $0\le t<1$, Haar orthogonality gives
$$
 \log k-\int\log|k-tG_A|
   = \sum_{j\ge1}\frac{t^j}{j k^j}
       \#\{(i_1,\ldots,i_j): A_{i_1}+\cdots+A_{i_j}=0\}.
$$
The comparison of coefficients is especially useful. If $K_A\subseteq K_B$, all the counts on the right are nondecreasing on passing from $A$ to $B$. A strict increase occurs whenever a new nonzero vector with nonnegative coordinates enters the kernel. Its word of length equal to its coordinate sum already gives a strict gap.

For any nonzero specialization the [small-value bound](Smyth/Limits/Expansion.lean) implies that the zero locus on its torus has measure zero. The inequalities
$$
 |k-G_A|\le 2|k-tG_A|,\qquad |k-tG_A|\le2k
$$
give an integrable majorant for the absolute logarithm, using [log_integrable](Smyth/Limits/Integral.lean). Dominated convergence retains the strict gap at $t=1$. The proof uses a single term as a lower bound, so there is no interchange of an unbounded series at the endpoint. The kernel zero has no nonempty returning word, hence gives measure $\log k$. See [Radial](Smyth/Length/Radial.lean), [Series](Smyth/Length/Series.lean) and [Positive](Smyth/Length/Positive.lean).

If a relation kernel contains a strictly positive vector, each strict enlargement introduces a nonnegative vector. Add a sufficiently large multiple of the positive vector to any new signed relation. This gives strict comparisons in all successive rank drops down to rank one. To start from the zero kernel, use the surjections with coordinates $x_{i+1}-N x_0$ for $N=1,2,\ldots$. Their kernels contain $(1,N,\ldots,N)$ and eventually exclude each fixed nonzero vector. The [two-matrix convergence theorem](Smyth/Limits/Uniform.lean) gives the limit. Induction then puts $\log k$ in the claimed layer, and [the general rank bound](LIMITS.md) excludes all other values there.

## Why the length gives an upper bound

Clear one of the monomials of a polynomial with $n+1$ nonzero terms. Every value is a specialization of an affine form $a_0+\sum_{i=1}^n a_iX_i$. All $a_i$ are nonzero integers with total absolute value at most $B$. Thus $n\le B-1$ and the list of such forms is finite. [Family](Smyth/Length/Family.lean) gives the integral reduction, explicitly allowing collisions.

Taking a derived set distributes over finite unions. The dimension bound for each form gives the claimed vanishing and also reproves closedness. For a value to survive $B-2$ derivatives the form must have $B$ terms, each of absolute value one, and the substitution must have full rank. Translation by half periods absorbs all relative signs. The remaining overall sign does not affect the measure.
