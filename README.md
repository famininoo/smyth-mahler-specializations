# Distinct Mahler measures under monomial specialization

This repository proves the **two-variable case of Question 2 in §9** of Chris Smyth, [*Closed sets of Mahler measures*](https://doi.org/10.1090/proc/13951) ([accepted manuscript, p. 12](https://webhomes.maths.ed.ac.uk/~chris/papers/Smyth_accepted230118.pdf#page=12), [arXiv](https://arxiv.org/abs/1606.04338)).

The polynomial

$$
F(X,Y)=(4-X-2Y)(8Y-XY-2)
$$

has a two-dimensional exponent polytope. The logarithmic Mahler measures of **all** its specializations by full-row-rank saturated Hermite normal forms with two columns are pairwise distinct. This includes the empty matrix, both axes, every primitive direction with either relative sign, and the identity. There is no bound on the exponents.

**Arbitrary dimension.** A second construction settles the rank-zero and rank-one part for every $k$. One full-dimensional integer polynomial separates the empty specialization and all primitive, positively oriented integer rows. See [the construction and proof](PRIMITIVE-ROWS.md) and [the Lean theorem](Smyth/Canonical.lean).

**Arbitrary matrices.** For the second polynomial, equality of two measures is equivalent to agreement of all integer relations between pairs of columns. This proves injectivity on saturated forms with disjoint row supports in every rank. An explicit collision shows the limit of this construction. See [the exact criterion](PAIR-RELATIONS.md), [the Lean statement](Smyth/Equation.lean) and [the injectivity theorem](Smyth/Disjoint.lean).

Smyth asks for all ranks for every $k\ge2$. The full question for $k\ge3$ remains open in this work. No priority claim is made.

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
lake env lean --run Verify.lean Smyth Smyth.smyth_question_2_of_two Smyth.all_forms Smyth.witness_dimension Smyth.tri_measure_unit Smyth.line_rate Smyth.rows_standard Smyth.standard_rows Smyth.Many.ranks_zero_one Smyth.Many.normalRow_iff Smyth.Many.primitive_iff Smyth.Many.rank_one Smyth.Many.read_all Smyth.Many.row_value Smyth.Many.product_width Smyth.Many.torus_ne Smyth.Many.all_two_coordinate_images Smyth.Many.all_binary_relations Smyth.Many.all_disjoint_forms Smyth.Many.saturated Smyth.Many.hermite Smyth.Many.fullRowRank Smyth.Many.example_collision Smyth.Many.output_product
```

The last command runs a standalone [checker](Verify.lean). It reads the proof dependencies, refuses any unexpected axiom, partial declaration or unsafe declaration, and replays the selected constants using Lean's kernel in a fresh environment. It also compares the types and proof terms of the twenty-three targets. See [verification output](verification.txt). The three permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

The proof uses Lean and Mathlib only. This is an AI-assisted research artifact developed with OpenAI Codex. Kernel checking establishes the displayed Lean theorems. The identification of these statements with the question in Smyth's paper can be checked against the definitions and the proof note.
