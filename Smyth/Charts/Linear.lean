import Smyth.Weighted.Uniform
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Fix r test columns. If their images are independent, adjoining a single
coordinate gives a kernel of rank at most one. All k resulting kernels
recover a matrix in the chart up to rational row space.
-/
noncomputable section
open Smyth.Many Finset
namespace Smyth.Spec.Chart
variable {k r s : ℕ} {κ ρ : Type}
abbrev Frame (k r : ℕ) := Fin r → Fin k → ℕ
abbrev Mat (κ : Type) (k : ℕ) := Columns κ (Fin k)

def tested (A : Mat κ k) (H : Frame k r) : Mat κ r :=
  fun i => imageVec A (fun l => (H i l:ℤ))

def view (A : Mat κ k) (H : Frame k r) (j : Fin k) : Columns κ (Option (Fin r))
  | none => A j
  | some i => tested A H i

def Independent (A : Mat κ k) (H : Frame k r) :=
  ∀ x, Hit (tested A H) x → x = 0

def matrixOf (A : Mat κ k) (H : Frame k r) (e : Fin r → κ) :
    Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => tested A H j (e i)

def Charted (A : Mat (Fin r) k) (H : Frame k r) := (matrixOf A H id).det ≠ 0

variable {A : Mat κ k} {B : Mat ρ k} {H : Frame k r}

lemma view_eq (A : Mat κ k) (H : Frame k r) (j : Fin k) (x : Vec (Option (Fin r))) :
    imageVec (view A H j) x = x none • A j + imageVec (tested A H) (fun i => x (some i)) := by
  rw [imageVec,Fintype.sum_option]
  rfl

lemma thin_view (h : Independent A H) (j : Fin k) : Thin (view A H j) := by
  have hx (x : Vec (Option (Fin r))) (h₁ : Hit (view A H j) x) (h₂ : x none = 0) : x = 0 := by
    rw [Hit,view_eq,h₂,zero_smul,zero_add] at h₁
    have he := h _ h₁
    funext i
    cases i with
    | none => exact h₂
    | some i => exact congrFun he i
  intro x y h₁ h₂ h₀
  have hne : x none ≠ 0 := fun he => h₀ (hx _ h₁ he)
  refine ⟨y none,x none,hne,sub_eq_zero.mp (hx _ ?_ ?_)⟩
  · apply hit_sub _ ((hit_smul hne).mpr h₂)
    by_cases hz : y none = 0
    · rw [hz,zero_smul];exact hit_zero _
    · exact (hit_smul hz).mpr h₁
  · change y none * x none - x none * y none = 0
    ring

open Matrix

lemma action (A : Mat κ k) (H : Frame k r) (e : Fin r → κ) (x : Vec (Fin r)) :
    (matrixOf A H e) *ᵥ x = fun i => imageVec (tested A H) x (e i) := by
  funext i
  rw [mulVec,dotProduct,imageVec_apply]
  exact sum_congr rfl (fun j _ => mul_comm _ _)

lemma det_independent {e : Fin r → κ} (h : (matrixOf A H e).det ≠ 0) :
    Independent A H := by
  intro x hx
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  rw [action,hx]
  rfl

lemma coordinate_relations {A : Mat (Fin r) k} (h : Charted A H) :
    ∃ (D : ℤ) (z : Fin k → Vec (Fin r)), D ≠ 0 ∧ ∀ j, imageVec (tested A H) (z j) = D • A j := by
  let M := matrixOf A H id
  refine ⟨M.det,fun j => M.adjugate *ᵥ A j,h,fun j => ?_⟩
  have eq : M *ᵥ M.adjugate *ᵥ A j = M.det • A j := by
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  exact (action A H id _).symm.trans eq

lemma transfer {a : ℤ} {z : Vec (Fin r)} {j : Fin k} (he : Same (view A H j) (view B H j))
    (ha : imageVec (tested A H) z = a • A j) :
    imageVec (tested B H) z = a • B j := by
  let x : Vec (Option (Fin r)) := fun i => Option.elim i (-a) z
  have h : Hit (view A H j) x := by
    rw [Hit,view_eq]
    change (-a) • A j + imageVec (tested A H) z = 0
    rw [ha,neg_smul,neg_add_cancel]
  have h' := (he x).mp h
  rw [Hit,view_eq] at h'
  change (-a) • B j + imageVec (tested B H) z = 0 at h'
  rw [neg_smul,neg_add_eq_zero] at h'
  exact h'.symm

def evalMap (A : Mat κ k) : Vec (Fin k) →ₗ[ℤ] Vec κ where
  toFun := imageVec A
  map_add' := by intro x y; simp only [imageVec,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intro a x
    simp [imageVec,smul_sum,mul_assoc]

lemma coordinates {D : ℤ} {z : Fin k → Vec (Fin r)} (hD : D ≠ 0)
    (he : ∀ j, imageVec (tested A H) (z j) = D • A j) (hi : Independent A H)
    (x : Vec (Fin k)) : Hit A x ↔ imageVec z x = 0 := by
  have eq : imageVec (tested A H) (imageVec z x) = D • imageVec A x := by
    change evalMap (tested A H) (∑ i, x i • z i) = D • (∑ i, x i • A i)
    rw [map_sum,smul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
    change x i • imageVec (tested A H) (z i) = _
    rw [he,smul_comm]
  refine ⟨fun hx => hi _ (by rw [Hit,eq,hx,smul_zero]),fun hx => ?_⟩
  rw [hx,show imageVec (tested A H) 0 = 0 from hit_zero _] at eq
  unfold Hit
  funext j
  exact (mul_eq_zero.mp (congrFun eq.symm j : D * imageVec A x j = 0)).resolve_left hD

lemma recover {A : Mat (Fin r) k} (ha : Charted A H) (hb : Independent B H)
    (he : ∀ j, Same (view A H j) (view B H j)) : Same A B := by
  obtain ⟨d,z,hd,hz⟩ := coordinate_relations ha
  have hh := det_independent ha
  exact fun x => (coordinates hd hz hh x).trans
    (coordinates hd (fun j => transfer (he j) (hz j)) hb x).symm

end Smyth.Spec.Chart
