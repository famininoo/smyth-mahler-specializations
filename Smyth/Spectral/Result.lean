import Smyth.Spectral.Rank
import Smyth.Local.Unique

/-!
# A polynomial separating every three-column monomial map

The kernel equivalence applies to arbitrary integer matrices, with no
hypothesis on the row rank or the size of the entries. For saturated
Hermite forms it gives injectivity, including the empty substitution.
-/
noncomputable section
open Smyth.Many
namespace Smyth.Spec

theorem three :
    ∃ P : MvPolynomial (Fin 3) ℤ, Full P ∧
      (∀ x : Fin 3 → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin 3)) (B : Columns (Fin s) (Fin 3)),
        matrixMeasure P A = matrixMeasure P B ↔
          ∀ x : Fin 3 → ℤ, (∑ i, x i • A i) = 0 ↔ (∑ i, x i • B i) = 0 := by
  obtain ⟨u⟩ := exists_data (Fin 3)
  exact ⟨u.P,u.full,u.torus,fun _ _ A B => u.distinct (three_cases A) (three_cases B)⟩

/-- The three-variable case of C. Smyth, Closed sets of Mahler measures,
§9, Question 2. -/
theorem smyth_question_2_of_three :
    ∃ P : MvPolynomial (Fin 3) ℤ, Full P ∧
      (∀ x : Fin 3 → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin 3)) (B : Columns (Fin s) (Fin 3)),
        SHNF A → SHNF B → matrixMeasure P A = matrixMeasure P B → r = s ∧ HEq A B := by
  obtain ⟨P,hP,hz,he⟩ := three
  exact ⟨P,hP,hz,fun r s A B ha hb h => ha.unique hb ((he r s A B).mp h)⟩

/-- The comparison laws of the same polynomial for any fixed number of columns. -/
theorem universal (k : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        (Same A B → matrixMeasure P A = matrixMeasure P B) ∧
        ((∀ x, Hit A x → Hit B x) → ¬Same A B → matrixMeasure P B < matrixMeasure P A) ∧
        ((Apart A B ∨ Thin A ∨ Thin B ∨ (Low A ∧ Low B)) →
          (matrixMeasure P A = matrixMeasure P B ↔ Same A B)) := by
  obtain ⟨u⟩ := exists_data (Fin k)
  refine ⟨u.P,u.full,u.torus,fun _ _ A B =>
    ⟨u.same,u.decreasing,fun hc => ⟨fun he => ?_,u.same⟩⟩⟩
  rcases hc with h|h|h|⟨h,h'⟩
  · exact u.disjoint h he
  · exact u.thin h he
  · exact fun x => (u.thin h he.symm x).symm
  · exact u.low h h' he

end Smyth.Spec
