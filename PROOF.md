# A separating polynomial for the two-column case

Let $A$ be an integer matrix whose two columns are $u,v$ and whose rows are independent. Write $F_A(z)=F(z^u,z^v)$, where $z$ runs through one unit circle for each row and $z^u=\prod_j z_j^{u_j}$. Write $m(F_A)$ for the average of $\log|F_A|$ with respect to normalized product Haar measure. Set $M(F_A)=\exp m(F_A)$. The empty product is $1$.

**Theorem.** For $F=(4-X-2Y)(8Y-XY-2)$, the map $A\mapsto m(F_A)$ is injective on the full-row-rank saturated Hermite normal forms with two columns. The exponent polytope of $F$ has dimension two.

This gives an affirmative answer for $k=2$ to [Question 2 in §9 of Smyth's paper](https://arxiv.org/pdf/1606.04338#page=12). It uses a reducible integer polynomial, as allowed in that question.

## 1. Matrices and integrals

By [Proposition 15](https://arxiv.org/pdf/1606.04338#page=7), a one-row form has coprime entries with its first nonzero entry positive. Thus the rows are $(1,0)$, $(0,1)$, or $(a,\pm b)$ with $a,b>0$ coprime. For two rows the ordinary Hermite conditions give $(a,b),(0,c)$ with $a,c>0$ and $0\le b<c$. Saturation of the last row gives $c=1$, so $b=0$, and saturation of the first gives $a=1$. The remaining form has zero rows. The definition [`Standard`](Smyth/Rows.lean) retains the gcd condition on the first row plus each integer multiple of the second.

The coefficients of $1,X,Y$ in $F$ are $-8,2,36$. Hence the differences of support vectors span $\mathbb R^2$. On the unit torus,

$$
|F(X,Y)|=|4-X-2Y|\ |8-X-2Y^{-1}|.
$$

Both factors are bounded away from zero. The averages of the continuous logarithms can therefore be iterated. Multiplication by the monomial $Y$ has no effect on the norm. This explains [`logIntegral`](Smyth/Rows.lean), whose recursion adds one normalized circle average per row.

For $N>3$, $N-z^a-2z^b$ has no zeros on the closed unit disk if $a,b\ge0$. Thus its multiplicative Mahler measure is its value at zero by the mean value property. Reversing the sign of both exponents preserves the average. Substituting the two axes gives $M=(4-2)(8-2)=12$ along $(1,0)$ and $M=(4-1)(8-1)=21$ along $(0,1)$. For the identity, average first over $Y$ at fixed $X$ and then over $X$ to get $4\cdot8=32$. The empty matrix gives $|F(1,1)|=5$.

## 2. A trinomial and its roots

More generally let $p$ be a prime, $p\mid N$, $N>p+1$, $a,b>0$ and $d=a+b$. Consider

$$
T(Z)=Z^d-NZ^b+p.
$$

On the unit circle $|-NZ^b|>|Z^d+p|$. There are exactly $b$ roots in the open unit disk and $a$ outside, with multiplicity.

The formal proof includes the argument for this root count. Call a winding $w$ a decomposition $T(e^{it})=\exp(iwt+g(t))$ with $g$ continuous and $g(0)=g(2\pi)$. Two such decompositions have equal $w$ by uniqueness of lifts through the complex exponential. Factoring out $-NZ^b$ leaves a function taking values in the disk of center $1$ and radius strictly below $1$, which admits a continuous logarithm. This gives winding $b$. In the root factorization each factor $Z-r$ with $|r|<1$ contributes $1$ by extracting $Z$, and each factor with $|r|>1$ contributes $0$ by extracting $-r$. See [the winding lemmas](Smyth/Winding.lean) and [the trinomial argument](Smyth/Trinomial.lean).

For a root $r$, the number $u_r=r^d/p=(N/p)r^b-1$ is an algebraic integer. Vieta's formula gives

$$
\prod_{T(r)=0}u_r=\frac{((-1)^d p)^d}{p^d}=(-1)^{d^2}.
$$

Each $u_r$ is consequently an algebraic unit. So is $|u_r|$, since its square is $u_r\overline u_r$ and the same argument applies to its inverse. Multiplying over the outside roots of the monic polynomial proves

$$
\frac{M(T)^d}{p^a}=\prod_{|r|>1}|u_r|
\quad\text{is an algebraic unit}.
$$

The proof in [`RootUnits.lean`](Smyth/RootUnits.lean) uses the multiset of all roots. No assumption about simple roots is needed.

## 3. Recovering a direction

For a positive real $x$ suppose there are positive integers $c,d$ such that $x^d/c$ is an algebraic unit. The quantity $\nu_p(x)=v_p(c)/d$ is determined by $x$. Indeed a second presentation $x^e/f$ makes $f^d/c^e$ a positive rational algebraic unit, hence $1$. This also proves additivity under products by taking common powers. [`Rate`](Smyth/Rate.lean) encodes this property as a relation, and its uniqueness theorem justifies the notation.

Use $p=2$ and denote the trinomial above by $T_N$. In a factor with opposite signs on the exponents, multiplication by $-Z^b$ turns $N-Z^a-2Z^{-b}$ into $T_N$. The factor with like signs contributes its constant term. For coprime $a,b>0$ we obtain

$$
\begin{aligned}
M(F_{(a,b)})&=4M(T_8), & \nu_2(M(F_{(a,b)}))&=2+\frac{a}{a+b},\\
M(F_{(a,-b)})&=8M(T_4), & \nu_2(M(F_{(a,-b)}))&=3+\frac{a}{a+b}.
\end{aligned}
$$

The two open intervals of possible rates are disjoint. Within each, equality of rates gives equality of $a/(a+b)$ and hence equality of the primitive pairs. No positive integer has a nonintegral rate. The remaining four measures are distinct positive integers as checked in §1. This exhausts the saturated forms. ∎
