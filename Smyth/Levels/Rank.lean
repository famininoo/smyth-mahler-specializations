import Smyth.Levels.Sequence
import Smyth.Charts.Result

/-!
An r-row saturated form is determined by integer relations supported
on at most r+1 coordinates, even against a form with more rows.
-/
noncomputable section
open Smyth.Many Smyth.Spec.Family Smyth.Spec.Chart Finset
open scoped Classical
namespace Smyth.Spec.Levels
variable {k r s m : ℕ} {κ : Type}

def place (a : Fin r → Fin k) (v : Vec (Fin r)) : Vec (Fin k) :=
  ∑ i, v i • Pi.single (a i) (1:ℤ)

lemma place_zero (a : Fin r → Fin k) (v : Vec (Fin r)) {j : Fin k}
    (h : j ∉ univ.image a) : place a v j = 0 := by
  rw [place,Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  have hj : j ≠ a i := fun he => h (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
  simp [Pi.single_eq_of_ne hj]

lemma place_map (M : Mat κ k) (a : Fin r → Fin k) (v : Vec (Fin r)) :
    imageVec M (place a v) = imageVec (tested M (coordinate a)) v := by
  change evalMap M (∑ i, v i • Pi.single (a i) (1:ℤ)) = _
  rw [map_sum,imageVec]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  congr 1
  change imageVec M (Pi.single (a i) 1) = _
  unfold tested coordinate
  congr 1
  funext j
  simp [Pi.single_apply]

def insertVec (a : Fin r → Fin k) (j : Fin k) (v : Vec (Option (Fin r))) :=
  v none • Pi.single j (1:ℤ) + place a (fun i => v (some i))

lemma restricted (M : Mat κ k) (a : Fin r → Fin k) (j : Fin k) (v : Vec (Option (Fin r))) :
    Hit (view M (coordinate a) j) v ↔ Hit M (insertVec a j v) := by
  have he : evalMap M (Pi.single j 1) = M j := by
    change imageVec M _ = _
    funext u
    simp [imageVec_apply,Pi.single_apply,ite_mul]
  rw [Hit,Hit,view_eq,insertVec]
  change _ ↔ evalMap M _ = 0
  rw [map_add,map_smul,he]
  exact iff_of_eq (congrArg (fun z => v none • M j + z = 0) (place_map M a _).symm)

theorem through_rank {A : Mat (Fin r) k} {B : Mat κ k} (hA : SHNF A)
    (he : Agree A B (r+1)) : Same A B := by
  obtain ⟨a,ha,_⟩ := hA.2
  have hp : (univ.image a).card ≤ r := by simpa using (card_image_le (s:=univ) (f:=a))
  apply recover (coord_charted ha)
  · intro x hx
    apply det_independent (coord_charted ha)
    have h := (he _ (hp.trans (Nat.le_succ _)) (place a x) (fun _ h => place_zero _ _ h)).mpr
      (by rw [Hit,place_map]; exact hx)
    rw [Hit,place_map] at h
    exact h
  · intro j x
    rw [restricted,restricted]
    apply he (insert j (univ.image a)) ((card_insert_le _ _).trans (Nat.add_le_add_right hp _))
    intro l hl
    simp only [mem_insert,not_or] at hl
    simp [insertVec,Pi.single_eq_of_ne hl.1,place_zero _ _ hl.2]

theorem prefix_unique {A : Mat (Fin r) k} {B : Mat (Fin s) k} (hA : SHNF A) (hB : SHNF B)
    (hm : 1 ≤ m) (hr : r ≤ m ∨ s ≤ m)
    (he : ∀ i < m, matrixMeasure (stage (Fin k) i) A = matrixMeasure (stage (Fin k) i) B) :
    r = s ∧ HEq A B := by
  apply hA.unique hB
  rcases hr with h|h
  · exact through_rank hA (agree_mono ((through _ hm).mp he) (Nat.add_le_add_right h _))
  · have ht : Agree B A (m+1) := (through _ hm).mp (fun i hi => (he i hi).symm)
    have hu := through_rank hB (agree_mono ht (Nat.add_le_add_right h _))
    exact fun x => (hu x).symm

end Smyth.Spec.Levels
