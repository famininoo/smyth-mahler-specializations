import Smyth.Length.Family

/-!
# A linear upper and lower bound for the Cantor–Bendixson height
of all Mahler measures of bounded coefficient length
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def codes (B n : ℕ) : Finset (Fin (n+1) → ℤ) :=
  (Fintype.piFinset (fun _ => Finset.Icc (-(B:ℤ)) B)).filter
    (fun a => weight a ≤ B ∧ ∀ i, a i ≠ 0)

lemma mem_codes {B n : ℕ} {a : Fin (n+1) → ℤ} :
    a ∈ codes B n ↔ weight a ≤ B ∧ ∀ i, a i ≠ 0 := by
  rw [codes,mem_filter]
  refine and_iff_right_of_imp (fun h => ?_)
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh : (a i).natAbs ≤ B := (single_le_sum (s:=univ) (f:=fun j => (a j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.1
  rw [mem_Icc]
  omega

theorem finite_union (B : ℕ) :
    budget B = ⋃ n ∈ range B, ⋃ a ∈ codes B n, genuine (affine a) 0 := by
  ext x
  simp only [Set.mem_iUnion,exists_prop,mem_range,mem_codes]
  constructor
  · intro h
    obtain ⟨n,hn,a,ha,hp,hx⟩ := lengths h
    exact ⟨n,hn,a,⟨ha,hp⟩,hx⟩
  · rintro ⟨n,_,a,⟨ha,_⟩,hx⟩
    exact ⟨n,affine a,(mass_le _).trans ha,hx⟩

lemma derivative_unions {ι : Type} (s : Finset ι) (F : ι → Set ℝ) :
    derivedSet (⋃ i ∈ s, F i) = ⋃ i ∈ s, derivedSet (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    exact Set.eq_empty_of_subset_empty ((isClosed_iff_derivedSet_subset _).mp isClosed_empty)
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert,derivedSet_union,ih,Finset.set_biUnion_insert]

lemma union_iteration (B j : ℕ) :
    derivedSet^[j] (budget B) =
      ⋃ n ∈ range B, ⋃ a ∈ codes B n, derivedSet^[j] (genuine (affine a) 0) := by
  induction j with
  | zero => exact finite_union B
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,derivative_unions]
    simp_rw [derivative_unions,Function.iterate_succ_apply']

theorem budget_closed (B : ℕ) : IsClosed (budget B) := by
  apply (isClosed_iff_derivedSet_subset _).mpr
  nth_rw 1 [finite_union]
  rw [derivative_unions]
  simp_rw [derivative_unions]
  intro x h
  obtain ⟨n,_,ha⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨a,hc,hx⟩ := Set.mem_iUnion₂.mp ha
  exact ⟨n,affine a,(mass_le a).trans (mem_codes.mp hc).1,
    (isClosed_iff_derivedSet_subset _).mp (genuine_closed _ _) hx⟩

theorem penultimate {B j : ℕ} {x : ℝ} (h : x ∈ derivedSet^[j+1] (budget B)) :
    ∃ n < B, ∃ a ∈ codes B n, j+2 ≤ n ∧ x ∈ genuine (affine a) (j+2) := by
  rw [union_iteration] at h
  obtain ⟨n,hn,ha⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨a,hc,hx⟩ := Set.mem_iUnion₂.mp ha
  have hg := genuine_upper _ j hx
  refine ⟨n,mem_range.mp hn,a,hc,?_,hg⟩
  obtain ⟨r,A,_,hr,_⟩ := hg
  rw [← dim_rank] at hr
  exact hr.trans (ofMatrix A).dim_le

theorem budget_upper (B : ℕ) (hB : 2 ≤ B) :
    derivedSet^[B-1] (budget B) = ∅ := by
  rw [show B-1=B-2+1 by omega]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x h
  obtain ⟨n,hn,a,_,hd,_⟩ := penultimate h
  omega

lemma monotone_derived (j : ℕ) : Monotone (fun s : Set ℝ => derivedSet^[j] s) :=
  (show Monotone (derivedSet (X:=ℝ)) from fun _ _ h => derivedSet_mono _ _ h).iterate j

theorem budget_lower (k B : ℕ) (hk : 2 ≤ k) (hb : 2*k ≤ B) :
    Real.log k ∈ derivedSet^[k-1] (budget B) := by
  have hh : genuine (form k) 0 ⊆ budget B :=
    fun _ h => ⟨k,form k,(form_mass k).trans hb,h⟩
  exact monotone_derived (k-1) hh ((linear_height _ hk).1.symm.subset (Set.mem_singleton _))

end Smyth.Length
