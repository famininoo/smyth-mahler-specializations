# Distinct Mahler measures under monomial specialization

This repository proves the **two- and three-variable cases of Question 2 in §9** of Chris Smyth, [*Closed sets of Mahler measures*](https://doi.org/10.1090/proc/13951) ([accepted manuscript, p. 12](https://webhomes.maths.ed.ac.uk/~chris/papers/Smyth_accepted230118.pdf#page=12), [arXiv](https://arxiv.org/abs/1606.04338)).

**Three variables.** A full-dimensional integer polynomial separates every full-row-rank saturated Hermite form with three columns. In fact it gives equal logarithmic measures for arbitrary integer matrices exactly when the integer relation kernels of the columns coincide. See [the construction](THREE.md) and [the two main Lean statements](Smyth/Spectral/Result.lean).

**Any number of variables.** The same method provides one polynomial for each $k$ with the comparison laws below. [The rank theorem](Smyth/Spectral/Ranks.lean) uses the real-span definition of saturation in [Smyth's paper](https://arxiv.org/pdf/1606.04338#page=3).

* A strict inclusion of relation kernels gives a strict inequality in the reverse direction.
* Distinct kernels with trivial intersection give distinct measures. A more general test only needs a bound on the number of short vectors in the symmetric difference.
* An equality of measures identifies two saturated Hermite forms whenever both have rank at most one, or at least one has rank at least $k-1$.

The proof uses a logarithmic Fourier expansion, a finite set of integer scales with separated ratios, and a Vandermonde matrix. [An auxiliary factor](Smyth/Local/Auxiliary.lean) preserves the one-row test even after multiplication by an arbitrary integer polynomial that never vanishes on the torus.

**Further results for Question 2.** With a polynomial chosen for each fixed bound $R$, there is [exponential separation](QUANTITATIVE.md) whenever the shortest distinguishing relation is at most $R$ times the shortest nonzero common relation. A [weighted construction](WEIGHTED.md) handles all ranks simultaneously under a condition on short common vectors. It includes arbitrary pairs of forms with bounded successive-minimum ratios. The density corollary in that note uses an external equidistribution theorem and is presented as a paper argument.

**All ranks with $k-1$ measurements.** For $k\ge2$ one list of $k-1$ full-dimensional integer polynomials recovers the complete integer relation lattice for every substitution. Its first $m$ measurements recover exactly the relations supported on at most $m+1$ columns. They separate any two saturated Hermite forms if the smaller rank is at most $m$. See [the proof](LEVELS.md) and the [Lean statements](Smyth/Levels/Result.lean).

One polynomial also suffices when the pivot columns are fixed, without any bounds on exponents. The [chart method](CHARTS.md) proves this directly and gives a separate longer list for all ranks. The original question asks for a single polynomial.

## True limit points

For an arbitrary integer polynomial in $k$ variables, let $M_j$ denote the nonzero specializations' logarithmic measures at ranks at least $j$. Write $D$ for the set of accumulation points. Then

$$
 D^j(M_0)\subseteq M_{j+1}\quad(j\ge1),\qquad D^k(M_0)=\varnothing\quad(k\ge1).
$$

This is sharp. For each $k\ge2$ our separating construction gives equality in every inclusion and a well ordered set of measures. Its $(k-1)$-st derived set consists of the original measure alone. For the three-variable construction the exact rank of an individual substitution determines which derived sets contain its value.

[The proof and the general rank-one test](LIMITS.md) address Smyth's Question 1. They include uniform approximation for two arbitrary matrices, an independent proof of the Boyd–Lawton limit in this setting, and explicit treatment of identically zero restrictions. The main statements are [genuine_upper](Smyth/Limits/Proper.lean), [true_iff, sharp and three_pointwise](Smyth/Limits/Question.lean).

For a small explicit example take $P=k-X_1-\cdots-X_k$, which vanishes at the identity. Its $(k-1)$-st derived set is exactly $\{\log k\}$, for every $k\ge2$. We also give [linear bounds in the coefficient length](LENGTH.md) for the sets admitting any number of variables.

## Earlier constructions

**A smaller witness in two variables.** The polynomial

$$
F(X,Y)=(4-X-2Y)(8Y-XY-2)
$$

has a two-dimensional exponent polytope. The logarithmic Mahler measures of **all** its specializations by full-row-rank saturated Hermite normal forms with two columns are pairwise distinct. This includes the empty matrix, both axes, every primitive direction with either relative sign, and the identity. There is no bound on the exponents.

**Earlier pairwise construction.** A separate construction settles the rank-zero and rank-one part for every $k$. One full-dimensional integer polynomial separates the empty specialization and all primitive, positively oriented integer rows. See [the construction and proof](PRIMITIVE-ROWS.md) and [the Lean theorem](Smyth/Canonical.lean).

**Arbitrary matrices.** For the second polynomial, equality of two measures is equivalent to agreement of all integer relations between pairs of columns. This proves injectivity on saturated forms with disjoint row supports in every rank. An explicit collision shows the limit of this construction. See [the exact criterion](PAIR-RELATIONS.md), [the Lean statement](Smyth/Equation.lean) and [the injectivity theorem](Smyth/Disjoint.lean).

Smyth asks for all ranks for every $k\ge2$. The full question for $k\ge4$ remains open in this work. No priority claim is made.

## Why the direction is recoverable

Write $M=\exp m$ for multiplicative Mahler measure. For a positive number $x$ such that $x^d/c$ is an algebraic unit, with $c,d$ positive integers, the rational number $v_2(c)/d$ is determined by $x$. For a primitive row $(a,\pm b)$ with $a,b>0$ it takes the following values.

| Saturated form | Information recovered from $M$ |
|---|---|
| $(a,b)$ | $2+a/(a+b)$ |
| $(a,-b)$ | $3+a/(a+b)$ |
| Empty, $(1,0)$, $(0,1)$, identity | $M$ itself is respectively $5,12,21,32$ |

The integer part distinguishes the two signs. The fractional part determines the reduced ratio. These values are nonintegral in the first two rows, whereas the four integer measures in the last row always give integral rates. [The proof](PROOF.md) explains the root count and the algebraic unit calculation.

## Formal result

The main two-variable declaration is [`Smyth.smyth_question_2_of_two`](Smyth/Two.lean). It constructs a polynomial in `MvPolynomial (Fin 2) ℤ`, proves full dimension and nonvanishing on the unit torus, and proves injectivity for the actual logarithmic integrals.

* [`Rows.lean`](Smyth/Rows.lean) defines the matrices and iterated normalized integrals. It proves both directions of the classification of forms. The matrix condition uses [Smyth's Proposition 15](https://arxiv.org/pdf/1606.04338#page=7).
* [`Pair.lean`](Smyth/Pair.lean) and [`Separate.lean`](Smyth/Separate.lean) evaluate the boundary cases and prove the separation.
* [`Winding.lean`](Smyth/Winding.lean) and [`Trinomial.lean`](Smyth/Trinomial.lean) count roots using uniqueness of continuous lifts along the exponential.
* [`RootUnits.lean`](Smyth/RootUnits.lean) and [`Rate.lean`](Smyth/Rate.lean) prove the invariant for general primes and trinomials.

## Reproduce the checks

Lean 4.33.1 and the Mathlib revision [0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) are pinned. With Elan and Git installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build Smyth
lake env lean --run Verify.lean Smyth $(cat theorems.txt)
```

The last command runs a standalone [checker](Verify.lean). It reads the proof dependencies, refuses any unexpected axiom, partial declaration or unsafe declaration, and replays the selected constants using Lean's kernel in a fresh environment. It also compares the types and proof terms of all the targets in [the list](theorems.txt). See [verification output](verification.txt). The three permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

The proof uses Lean and Mathlib only. This is an AI-assisted research artifact developed with OpenAI Codex. Kernel checking establishes the displayed Lean theorems. The identification of these statements with the question in Smyth's paper can be checked against the definitions and the proof note.
