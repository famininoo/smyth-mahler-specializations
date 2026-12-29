import Smyth.Limits.Values
import Smyth.Spectral.Ranks

/-!
# True limit points for the separating polynomials in every dimension

Every specialization of rank at least two is a limit from below. The
derived sets are described as images of whole rank strata, with equality
of values allowed between different ranks. When k = 3 the separating
theorem removes this last ambiguity.
-/
noncomputable section
open Smyth.Many Smyth.Spec Filter
open scoped Classical Topology
namespace Smyth.Limits

variable {k r s : ℕ}

open RelSpace

def Levels (P : Poly k) : Prop :=
  ∀ j : ℕ, derivedSet^[j+1] (values P 0) = values P (j+2)

theorem levels (u : Data (Fin k)) : Levels u.P := by
  intro j
  have h := uniform_data u
  rw [h.image,h.image,iterated h.tests (decreasing_data u)]

theorem values_well_ordered (u : Data (Fin k)) :
    (values u.P 0).WellFoundedOn (· < ·) := by
  have h := uniform_data u
  rw [h.image]
  exact well_ordered h.tests (decreasing_data u)

/-- A sharp rank bound with all four extreme ranks separated. -/
theorem true_limits (k : ℕ) :
    ∃ P : Poly k, Full P ∧ (∀ z : Fin k → ℂ, (∀ i, ‖z i‖ = 1) → atTorus P z ≠ 0) ∧
      (values P 0).WellFoundedOn (· < ·) ∧ IsClosed (values P 0) ∧
      (∀ j : ℕ, derivedSet^[j+1] (values P 0) = values P (j+2)) ∧
      (∀ (r s : ℕ) (A : MatrixAt k r) (B : MatrixAt k s),
        SHNF A → SHNF B → ((r ≤ 1 ∧ s ≤ 1) ∨ k ≤ r+1 ∨ k ≤ s+1) →
        matrixMeasure P A = matrixMeasure P B → r = s ∧ HEq A B) := by
  obtain ⟨u⟩ := exists_data (Fin k)
  have hu := uniform_data u
  refine ⟨u.P,u.full,u.torus,values_well_ordered u,?_,levels u,?_⟩
  · rw [hu.image];exact closed hu.tests _
  · intro r s A B ha hb hh he
    apply ha.unique hb
    rcases hh with ⟨hr,hs⟩|hr|hs
    · exact u.low (low_rank A hr) (low_rank B hs) he
    · exact u.thin (high ha hr) he
    · exact fun x => (u.thin (high hb hs) he.symm x).symm

theorem exact_height {k : ℕ} (hk : 2 ≤ k) (u : Data (Fin k)) :
    derivedSet^[k-1] (values u.P 0) =
      {matrixMeasure u.P (matrix (LinearMap.id : V k →ₗ[ℤ] V k))} ∧
    derivedSet^[k] (values u.P 0) = ∅ := by
  have h := levels u (k-2)
  rw [show k-2+1=k-1 by omega,show k-2+2=k by omega] at h
  refine ⟨h.trans (uniform_data u).top,?_⟩
  have e := levels u (k-1)
  rw [show k-1+1=k by omega,show k-1+2=k+1 by omega,(uniform_data u).image (k+1)] at e
  exact e.trans (empty _)

/-- In three variables no lower-rank substitution coincides with a
higher-rank one, so the statement is pointwise for every matrix. -/
theorem three_exact :
    ∃ P : Poly 3, Full P ∧ (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ = 1) → atTorus P z ≠ 0) ∧
      ∀ (r : ℕ) (A : MatrixAt 3 r) (j : ℕ),
        matrixMeasure P A ∈ derivedSet^[j+1] (values P 0) ↔ j+2 ≤ rank A := by
  obtain ⟨u⟩ := exists_data (Fin 3)
  refine ⟨u.P,u.full,u.torus,fun r A j => ?_⟩
  rw [levels u j]
  refine ⟨?_,fun h => ⟨r,A,h,rfl⟩⟩
  rintro ⟨s,B,hr,he⟩
  have hk : ofMatrix B = ofMatrix A := RelSpace.ext
    ((u.distinct (three_cases B) (three_cases A)).mp he)
  rwa [← dim_rank,← hk,dim_rank]

end Smyth.Limits
