import Smyth.Charts.Product

/-! The chart comparison needs only the smaller matrix to be of full
row rank r. The second can have more rows. -/
noncomputable section
open Smyth.Many
namespace Smyth.Spec.Chart

variable {k r s : ℕ} {H : Frame k r} {A : Mat (Fin r) k} {B : Mat (Fin s) k}

theorem chart_same (w : Plan k r) (ha : Charted A H) (hb : Independent B H)
    (h : matrixMeasure (product w H) A = matrixMeasure (product w H) B) :
    Same A B := by
  rw [chart_measure,chart_measure] at h
  have he := w.simultaneous (all_thin (det_independent ha)) (all_thin hb) h
  exact recover ha hb (fun j => he (.inr j))

theorem chart_unique (w : Plan k r) (hs : SHNF A) (ht : SHNF B)
    (ha : Charted A H) (hb : Independent B H)
    (h : matrixMeasure (product w H) A = matrixMeasure (product w H) B) :
    r = s ∧ HEq A B :=
  hs.unique ht (chart_same w ha hb h)

theorem in_chart (H : Frame k r) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (s : ℕ) (A : Mat (Fin r) k) (B : Mat (Fin s) k),
        SHNF A → SHNF B → Charted A H → Independent B H →
        matrixMeasure P A = matrixMeasure P B → r = s ∧ HEq A B := by
  obtain ⟨w⟩ := schedule (Axis (k:=k) r)
  exact ⟨product w H, product_full w H, product_ne w H,
    fun _ _ _ hs ht ha hb he => chart_unique w hs ht ha hb he⟩

end Smyth.Spec.Chart
