import Smyth.Spectral.Character
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Packing translates of small-value sets

A finite second-order union bound and equally separated values of a
single nontrivial character suffice. No constants depend on the frequency
or the dimension of the torus.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance probability : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

lemma overlap_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (A : Fin N → Set X) (ha : ∀ i, MeasurableSet (A i))
    {v C : ℝ} (hv : ∀ i, μ.real (A i) = v) (hc : 0 ≤ C)
    (hb : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ C / N^2) :
    v ≤ (C+1)/N := by
  let U := fun i => ⋃ j ∈ univ.erase i, A j
  let D := fun i => A i \ U i
  have hD (i) : MeasurableSet (D i) :=
    (ha i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ha j)
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin N))) D := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun x hx hx' => hx.2
      (Set.mem_iUnion₂.mpr ⟨j,mem_erase.mpr ⟨h.symm,mem_univ _⟩,hx'.1⟩)
  have hsum : ∑ i, μ.real (D i) ≤ 1 := by
    rw [← measureReal_biUnion_finset dis (fun i _ => hD i)]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
  have hsub (i) : v ≤ μ.real (D i) + C / N := by
    rw [← hv i]
    have e : A i ⊆ D i ∪ (⋃ j ∈ univ.erase i, A i ∩ A j) := by
      intro x hx
      by_cases h : x ∈ U i
      · obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp h
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,hx,hxj⟩)
      · exact Or.inl ⟨hx,h⟩
    refine (measureReal_mono e).trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ (fun j hj => hb i j (ne_of_mem_erase hj).symm)).trans ?_
    rw [nsmul_eq_mul]
    have he : (univ.erase i).card ≤ N := by simp
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsub i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib] at h
  rw [mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

abbrev Torus (r : ℕ) := Fin r → U

lemma wave_shift (v : Vec (Fin r)) (x y : Torus r) :
    wave v (x+y) = wave v x * wave v y := by
  simp [wave,linear_add,root,AddCircle.toCircle_add]

lemma phase (v : Vec (Fin r)) (hv : v ≠ 0) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ x : Torus r, (wave v x).re = t := by
  obtain ⟨i,hi⟩ := some_coord hv
  obtain ⟨x,hx⟩ := divide hi (((Real.arccos t / (2 * Real.pi) : ℝ)):U)
  refine ⟨Pi.single i x,?_⟩
  rw [wave,on_single,hx]
  simp only [root,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one]
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ) * Real.pi ≠ 0),Complex.exp_re]
  simpa using Real.cos_arccos (by linarith : -1 ≤ t) h1

lemma separated {N : ℕ} (hN : 0 < N) {v : Vec (Fin r)} (hv : v ≠ 0) :
    ∃ y : Fin N → Torus r, ∀ i j, i ≠ j →
      1 ≤ (N:ℝ) * ‖wave v (y i) - wave v (y j)‖ := by
  choose y hy using fun i : Fin N => phase v hv (i.val / (N:ℝ)) (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt.le))
  refine ⟨y,?_⟩
  intro i j h
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))
  rw [Complex.sub_re,hy,hy,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),
    mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  have he : (1:ℤ) ≤ |(i.val:ℤ) - j.val| := by
    have : (0:ℤ) < |(i.val:ℤ) - j.val| := abs_pos.mpr (sub_ne_zero.mpr (by omega))
    omega
  exact_mod_cast he

end Smyth.Limits
