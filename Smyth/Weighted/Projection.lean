import Smyth.Weighted.Degree

/-! Coordinate sections of relation lattices. -/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec.Family

variable {ι κ ρ : Type}

abbrev Coord (j : Finset ι) := ↥j

def sectionMap (A : Columns κ ι) : (j : Finset ι) → Columns κ (Coord j) :=
  fun _ i => A i.val

def extend (j : Finset ι) (x : Vec (Coord j)) : Vec ι :=
  fun i => if h : i ∈ j then x ⟨i,h⟩ else 0

def shrink (j : Finset ι) (x : Vec ι) : Vec (Coord j) := fun i => x i.val

def Within (j : Finset ι) (x : Vec ι) := ∀ i, i ∉ j → x i = 0

lemma within (j : Finset ι) (x : Vec (Coord j)) : Within j (extend j x) :=
  fun _ h => dif_neg h

@[simp] lemma shrink_extend (j : Finset ι) (x : Vec (Coord j)) :
    shrink j (extend j x) = x := by
  funext i
  simp [shrink,extend,i.property]

lemma extend_shrink {j : Finset ι} {x : Vec ι} (h : Within j x) :
    extend j (shrink j x) = x := by
  funext i
  by_cases hi : i ∈ j
  · simp [extend,hi,shrink]
  · simp [extend,hi,h _ hi]

lemma extend_inj (j : Finset ι) : Function.Injective (extend j) :=
  Function.LeftInverse.injective (shrink_extend j)

@[simp] lemma extend_zero (j : Finset ι) : extend j 0 = 0 := by
  funext i
  simp [extend]

variable [Fintype ι] {A : Columns κ ι} {B : Columns ρ ι}
  {x : Vec ι} {j : Finset ι}

lemma len_shrink (h : Within j x) : len (shrink j x) = len x := by
  have he : ∑ i ∈ j, (x i).natAbs = len x :=
    sum_subset (subset_univ _) (fun i _ hi => by simp [h i hi])
  rw [sum_subtype j (p:=(· ∈ j)) (fun _ => Iff.rfl)] at he
  exact he

@[simp] lemma len_extend (j : Finset ι) (v : Vec (Coord j)) :
    len (extend j v) = len v := by
  simpa using (len_shrink (within j v)).symm

lemma image_shrink (A : Columns κ ι) (h : Within j x) :
    imageVec (sectionMap A j) (shrink j x) = imageVec A x := by
  have he : ∑ i ∈ j, x i • A i = imageVec A x :=
    sum_subset (subset_univ _) (fun i _ hi => by rw [h i hi,zero_smul])
  rw [sum_subtype j (p:=(· ∈ j)) (fun _ => Iff.rfl)] at he
  exact he

lemma image_extend (A : Columns κ ι) (j : Finset ι) (v : Vec (Coord j)) :
    imageVec A (extend j v) = imageVec (sectionMap A j) v := by
  simpa using (image_shrink A (within j v)).symm

lemma hit_extend (A : Columns κ ι) (j : Finset ι) (v : Vec (Coord j)) :
    Hit A (extend j v) ↔ Hit (sectionMap A j) v := by
  rw [Hit,Hit,image_extend]

lemma diff_shrink (h : Within j x) :
    Different (sectionMap A j) (sectionMap B j) (shrink j x) ↔ Different A B x := by
  simp only [Different,Hit,image_shrink _ h]

lemma diff_extend (A : Columns κ ι) (B : Columns ρ ι) (j : Finset ι) (v : Vec (Coord j)) :
    Different A B (extend j v) ↔ Different (sectionMap A j) (sectionMap B j) v := by
  simp only [Different,hit_extend]

def weight (L : ℕ) (j : Finset ι) := L ^ j.card

omit [Fintype ι] in
lemma weight_pos {L : ℕ} (hL : 0 < L) (j : Finset ι) : 0 < weight L j := pow_pos hL _

lemma weight_le {L : ℕ} (hL : 0 < L) (j : Finset ι) :
    weight L j ≤ L ^ Fintype.card ι :=
  Nat.pow_le_pow_right hL (card_le_univ j)

omit [Fintype ι] in
lemma weight_erase {L : ℕ} {i : ι} (h : i ∈ j) :
    L * weight L (j.erase i) = weight L j := by
  unfold weight
  rw [←pow_succ',card_erase_add_one h]

lemma initial_full {n L : ℕ}
    (hi : ∀ j, Threshold (sectionMap A j) (sectionMap B j) (weight L j) n)
    (h : Different A B x) :
    n ≤ L ^ Fintype.card ι * len x := by
  have hw : Within univ x := by simp [Within]
  have hh := hi univ _ ((diff_shrink hw).mpr h)
  simpa only [weight,card_univ,len_shrink hw] using hh

end Smyth.Spec.Family
