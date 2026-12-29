import Smyth.Levels.Rank

/-!
For k≥2 a vector of k−1 logarithmic Mahler measures recovers every
integer column relation of every k-column matrix. A prefix of m readings
recovers precisely the relations on m+1 or fewer coordinates.
-/
noncomputable section
open Smyth.Many Smyth.Spec.Family Finset
namespace Smyth.Spec.Levels

theorem kernel_readings (k : ℕ) (hk : 2 ≤ k) :
    ∃ F : Fin (k-1) → MvPolynomial (Fin k) ℤ,
      (∀ i, Full (F i) ∧ ∀ x : Fin k → ℂ, (∀ j, ‖x j‖ = 1) → atTorus (F i) x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        (∀ i, matrixMeasure (F i) A = matrixMeasure (F i) B) ↔
          ∀ x : Fin k → ℤ, (∑ i, x i • A i) = 0 ↔ (∑ i, x i • B i) = 0 := by
  refine ⟨fun i => stage (Fin k) i.val,fun _ => stage_properties _ _,
    fun r s A B => ?_⟩
  change _ ↔ Same A B
  have hm : 1 ≤ k-1 := by omega
  constructor
  · intro he
    have ha : Agree A B (k-1+1) := (through _ hm).mp (fun i hi => he ⟨i,hi⟩)
    rw [show k-1+1 = Fintype.card (Fin k) by rw [Fintype.card_fin];omega] at ha
    exact agree_all ha
  · intro hs i
    exact (through (A:=A) (B:=B) _ hm).mpr (fun _ _ x _ => hs x) _ i.isLt

theorem short_family (k : ℕ) (hk : 2 ≤ k) :
    ∃ F : Fin (k-1) → MvPolynomial (Fin k) ℤ,
      (∀ i, Full (F i) ∧ ∀ x : Fin k → ℂ, (∀ j, ‖x j‖ = 1) → atTorus (F i) x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        SHNF A → SHNF B →
        (∀ i, matrixMeasure (F i) A = matrixMeasure (F i) B) → r = s ∧ HEq A B := by
  obtain ⟨F,hF,he⟩ := kernel_readings k hk
  exact ⟨F,hF,fun r s A B hA hB h => hA.unique hB ((he r s A B).mp h)⟩

theorem rank_readings (k m : ℕ) (hm : 1 ≤ m) :
    ∃ F : Fin m → MvPolynomial (Fin k) ℤ,
      (∀ i, Full (F i) ∧ ∀ x : Fin k → ℂ, (∀ j, ‖x j‖ = 1) → atTorus (F i) x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        SHNF A → SHNF B → (r ≤ m ∨ s ≤ m) →
        (∀ i, matrixMeasure (F i) A = matrixMeasure (F i) B) → r = s ∧ HEq A B :=
  ⟨fun i => stage (Fin k) i.val,fun _ => stage_properties _ _,
    fun _ _ _ _ hA hB hr he => prefix_unique hA hB hm hr (fun i hi => he ⟨i,hi⟩)⟩

end Smyth.Spec.Levels
