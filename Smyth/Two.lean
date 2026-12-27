import Smyth.Rows
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Smyth's Question 2 in two variables

Source: Chris Smyth, Closed sets of Mahler measures, §9 Question 2.
The matrix format uses §3, Proposition 15.  The dimension condition is
that the differences of exponent vectors span the entire real plane.
-/
noncomputable section
open MvPolynomial
namespace Smyth

abbrev Bivariate := MvPolynomial (Fin 2) ℤ

def witness : Bivariate :=
  (C 4 - X 0 - C 2 * X 1) * (C 8 * X 1 - X 0 * X 1 - C 2)

def evaluate (P : Bivariate) (x y : ℂ) : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => if i = 0 then x else y) P

theorem witness_eval : evaluate witness = F := by
  funext x y
  simp [evaluate,witness,F]

def exponents (m : Fin 2 →₀ ℕ) : Fin 2 → ℝ := fun i => m i

def FullDimension (P : Bivariate) : Prop :=
  Submodule.span ℝ {v : Fin 2 → ℝ | ∃ u ∈ P.support, ∃ w ∈ P.support,
    v = exponents u - exponents w} = ⊤

lemma expanded : witness =
    C (-8) + C 2 * X 0 + C 36 * X 1 - C 12 * X 0 * X 1 -
    C 16 * X 1 * X 1 + X 0 * X 0 * X 1 + C 2 * X 0 * X 1 * X 1 := by
  unfold witness
  simp only [map_neg,map_ofNat]
  ring

lemma support0 : 0 ∈ witness.support := by
  rw [MvPolynomial.mem_support_iff,expanded]
  simp only [MvPolynomial.coeff_mul_X',MvPolynomial.coeff_C,MvPolynomial.coeff_add,
    MvPolynomial.coeff_sub]
  norm_num

lemma supportX (i : Fin 2) : Finsupp.single i 1 ∈ witness.support := by
  rw [MvPolynomial.mem_support_iff,expanded]
  fin_cases i <;>
    simp only [MvPolynomial.coeff_mul_X',MvPolynomial.coeff_C,MvPolynomial.coeff_add,
      MvPolynomial.coeff_sub,MvPolynomial.coeff_X] <;> norm_num <;> split <;> norm_num

theorem witness_dimension : FullDimension witness := by
  unfold FullDimension
  let S := {v : Fin 2 → ℝ | ∃ u ∈ witness.support, ∃ w ∈ witness.support,
    v = exponents u - exponents w}
  have h (i : Fin 2) : exponents (Finsupp.single i 1) ∈ Submodule.span ℝ S := by
    apply Submodule.subset_span
    exact ⟨_,supportX i,0,support0,by ext; simp [exponents]⟩
  rw [eq_top_iff]
  intro v _
  have e : v = v 0 • exponents (Finsupp.single 0 1) +
      v 1 • exponents (Finsupp.single 1 1) := by
    ext i
    fin_cases i <;> simp [exponents]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ (v 0) (h 0)) (Submodule.smul_mem _ (v 1) (h 1))

/-- The rank-zero row list, all primitive one-row forms, and the full-rank
identity are compared in one statement. The witness is nonvanishing even
before restricting to a subtorus. -/
theorem smyth_question_2_of_two :
    ∃ P : Bivariate, FullDimension P ∧
      (∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → evaluate P x y ≠ 0) ∧
      Set.InjOn (fun A => logIntegral A (evaluate P)) {A | Standard A} := by
  refine ⟨witness,witness_dimension,?_⟩
  rw [witness_eval]
  exact ⟨fun _ _ hx hy => F_ne hx hy,all_forms⟩

end Smyth
