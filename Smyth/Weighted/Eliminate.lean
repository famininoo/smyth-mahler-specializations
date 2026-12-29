import Smyth.Weighted.Projection

/-!
A short common relation may be used to eliminate one coordinate of a
short difference. The weight reduction exceeds the possible growth
in the unweighted length. Thus such a projection has no retained terms.
-/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec.Family

variable {ι κ ρ : Type} [Fintype ι]
  {A : Columns κ ι} {B : Columns ρ ι} {x y : Vec ι}
  {n L R : ℕ} {j : Finset ι}

def eliminate (x y : Vec ι) (i : ι) := y i • x - x i • y

lemma eliminate_length (x y : Vec ι) (i : ι) :
    len (eliminate x y i) ≤ 2 * len y * len x := by
  refine (len_sub _ _).trans ?_
  rw [len_smul,len_smul]
  exact (add_le_add (Nat.mul_le_mul_right _ (len_coord y i))
    (Nat.mul_le_mul_right _ (len_coord x i))).trans (by nlinarith)

lemma eliminate_hit (hy : Hit A y) {i : ι} (hi : y i ≠ 0) :
    Hit A (eliminate x y i) ↔ Hit A x := by
  have hz : Hit A (x i • y) := by
    by_cases h : x i = 0
    · rw [h,zero_smul];exact hit_zero _
    · exact (hit_smul h).mpr hy
  refine ⟨fun h => ?_,fun h => hit_sub ((hit_smul hi).mpr h) hz⟩
  have he : Hit A (-(x i • y)) := by simpa using hit_sub (hit_zero A) hz
  have hh := hit_sub h he
  unfold eliminate at hh
  rw [sub_neg_eq_add,sub_add_cancel] at hh
  exact (hit_smul hi).mp hh

lemma no_terms (hi : ∀ s, Threshold (sectionMap A s) (sectionMap B s) (weight L s) n)
    (hn : 0 < n) (hr : 4*R < L) {y' : Vec (Coord j)}
    (hy : Hit (sectionMap A j) y') (hy' : Hit (sectionMap B j) y')
    (hne : y' ≠ 0) (hsmall : len y' ≤ R) :
    trim (sectionMap A j) (sectionMap B j) (weight L j) n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hL : 0 < L := by omega
  obtain ⟨hu₁,hu₂⟩ := (mem_trim (weight_pos hL j)).mp hv
  let x := extend j v
  let y := extend j y'
  have h₁ : Hit A y := (hit_extend A _ _).mpr hy
  have h₂ : Hit B y := (hit_extend B _ _).mpr hy'
  have h₃ : y ≠ 0 := by
    intro he
    exact hne (extend_inj j (he.trans (extend_zero j).symm))
  obtain ⟨i,hi₀⟩ := some_coord h₃
  have hmem : i ∈ j := by
    by_contra h
    exact hi₀ (within j y' _ h)
  have hw : Within (j.erase i) (eliminate x y i) := by
    intro l hl
    by_cases he : l = i
    · subst l
      change y i * x i - x i * y i = 0
      ring
    · have hlj : l ∉ j := fun h => hl (mem_erase.mpr ⟨he,h⟩)
      have hz₁ : x l = 0 := within j v l hlj
      have hz₂ : y l = 0 := within j y' l hlj
      simp [eliminate,hz₁,hz₂]
  have hd : Different A B (eliminate x y i) := by
    rw [Different,eliminate_hit h₁ hi₀,eliminate_hit h₂ hi₀]
    exact (diff_extend A B j v).mpr hu₂
  have he := hi _ _ ((diff_shrink hw).mpr hd)
  rw [len_shrink hw] at he
  have he' := Nat.mul_le_mul_left L he
  rw [←mul_assoc,weight_erase hmem] at he'
  have hb := eliminate_length x y i
  unfold y x at hb
  rw [len_extend,len_extend] at hb
  have hb' : len (eliminate x y i) ≤ 2*R*len v :=
    hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsmall))
  have hc := he'.trans (Nat.mul_le_mul_left _ hb')
  have hl := Nat.mul_le_mul_left (2*R) hu₁
  have ht := Nat.mul_lt_mul_of_pos_right hr hn
  nlinarith only [hc,hl,ht]

end Smyth.Spec.Family
