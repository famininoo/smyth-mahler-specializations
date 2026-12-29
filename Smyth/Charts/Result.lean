import Smyth.Charts.Finite
import Mathlib.LinearAlgebra.Matrix.Block

/-!
Single-measure injectivity on every fixed coordinate chart, and
the cubic bound for simultaneous injectivity on all integer matrices
in saturated Hermite form.
-/
noncomputable section
open Smyth.Many Matrix Finset
namespace Smyth.Spec.Chart

variable {k r : ℕ}

def coordinate (a : Fin r → Fin k) : Frame k r := fun i l => if l = a i then 1 else 0

lemma coordinate_matrix (A : Mat (Fin r) k) (a : Fin r → Fin k) (i j : Fin r) :
    matrixOf A (coordinate a) id i j = A (a j) i := by
  simp [matrixOf,tested,coordinate,imageVec_apply]

lemma coord_charted {A : Mat (Fin r) k} {a : Fin r → Fin k}
    (h : Pivot A a) : Charted A (coordinate a) := by
  have he : (matrixOf A (coordinate a) id).IsUpperTriangular := by
    intro i j hj
    exact (coordinate_matrix A a i j).trans ((h.2 i).2 _ (h.1 hj))
  rw [Charted,det_of_isUpperTriangular he]
  exact prod_ne_zero_iff.mpr (fun i _ => by rw [coordinate_matrix];exact (h.2 i).1.ne')

theorem fixed_pivots (a : Fin r → Fin k) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ A B : Mat (Fin r) k, SHNF A → SHNF B → Pivot A a → Pivot B a →
        matrixMeasure P A = matrixMeasure P B → A = B := by
  obtain ⟨P,hP,ht,he⟩ := in_chart (coordinate a)
  exact ⟨P,hP,ht,fun A B hA hB ha hb h => eq_of_heq
    (he r A B hA hB (coord_charted ha) (det_independent (coord_charted hb)) h).2⟩

lemma double_sum (k : ℕ) : (∑ i : Fin k, 2*i.val) + k = k^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith

lemma samples_sum (k : ℕ) : 3 * (∑ i : Fin k, samples k i.val) = k^3 + 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    have he (i : Fin k) : samples (k+1) i.val = samples k i.val + 2*i.val := by
      unfold samples
      rw [show k+1-i.val = k-i.val+1 by omega]
      ring
    simp_rw [he]
    rw [sum_add_distrib]
    have hl : samples (k+1) k = 2*k+1 := by simp [samples]
    rw [hl]
    linear_combination ih + 3 * double_sum k

theorem card (k : ℕ) : Fintype.card (Index k) = (k^3+2*k)/3 := by
  unfold Index
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have := samples_sum k
  omega

theorem joint (k : ℕ) :
    ∃ F : Fin ((k^3 + 2*k)/3) → MvPolynomial (Fin k) ℤ,
      (∀ i, Full (F i) ∧ ∀ x : Fin k → ℂ, (∀ j, ‖x j‖ = 1) → atTorus (F i) x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Mat (Fin r) k) (B : Mat (Fin s) k),
        SHNF A → SHNF B →
        (∀ i, matrixMeasure (F i) A = matrixMeasure (F i) B) → r = s ∧ HEq A B := by
  obtain ⟨F,hF,he⟩ := finite_family k
  let e := Fintype.equivFinOfCardEq (card k)
  refine ⟨fun i => F (e.symm i),fun i => hF _,fun r s A B ha hb h =>
    he r s A B ha hb (fun i => ?_)⟩
  simpa using h (e i)

end Smyth.Spec.Chart
