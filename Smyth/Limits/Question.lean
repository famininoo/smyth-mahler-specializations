import Smyth.Limits.Witness

/-!
# A rank-one criterion for true limit points

The higher-rank image A is fixed once and for all. The one-row
directions may vary with the cutoff. They must satisfy all relations of
A and no new short ones, and their measures must differ from the target.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

open RelSpace

lemma short_test (k N : ℕ) :
    ∃ s : Finset (V k), ∀ x : V k, len x ≤ N → x ∈ s := by
  refine ⟨Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(N:ℤ)) N),?_⟩
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := (len_coord x i).trans hx
  rw [mem_Icc]
  omega

lemma to_row (P : Poly k) (L : RelSpace k) (h : L.dim = 1) :
    ∃ B : MatrixAt k 1, matrixMeasure P B = readAt P L ∧
      ∀ x, Hit B x ↔ x ∈ L.val := by
  rw [← h]
  exact ⟨L.chart,rfl,hit_chart L⟩

theorem true_iff (P : Poly k) (y : ℝ) :
    y ∈ derivedSet (genuine P 0) ↔
      ∃ r : ℕ, ∃ A : MatrixAt k r, 2 ≤ rank A ∧ Proper P A ∧ matrixMeasure P A = y ∧
        ∀ N : ℕ, ∃ B : MatrixAt k 1, Proper P B ∧ matrixMeasure P B ≠ y ∧
          (∀ x, Hit A x → Hit B x) ∧ (∀ x, len x ≤ N → Hit B x → Hit A x) := by
  constructor
  · intro h
    have hy := derivedSet_mono _ _ (genuine_subset P 0) h
    rw [(two_matrix P).image] at hy
    obtain ⟨K,hk,e,hh⟩ := near_limit (two_matrix P).tests hy
    have ha : Proper P K.chart := by
      obtain ⟨L,_,hle,_,_,hne⟩ := hh ∅
      by_contra hn
      apply hne
      apply zero_measure (vanishes_mono hn ?_)
      intro x hx
      rw [hit_chart] at hx ⊢
      exact hle.le hx
    refine ⟨_,K.chart,by rwa [← dim_rank,chart_kernel],ha,e,?_⟩
    intro N
    obtain ⟨S,hS⟩ := short_test k N
    obtain ⟨L,hl,hle,hm,hne,hz⟩ := hh S
    obtain ⟨B,he,hb⟩ := to_row P L hl
    refine ⟨B,Classical.byContradiction (fun h0 => hz (he.symm.trans (zero_measure h0))),
      fun h0 => hne (he.symm.trans (h0.trans e.symm)),?_,?_⟩
    · exact fun x hx => (hb x).mpr (hle.le ((hit_chart K x).mp hx))
    · exact fun x hx hg => (hit_chart K x).mpr ((hm x (hS x hx)).mp ((hb x).mp hg))
  rintro ⟨r,A,_,_,rfl,h⟩
  rw [mem_derivedSet,accPt_iff_nhds]
  intro U hU
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N,hn⟩ := uniform_length P ε hε
  obtain ⟨B,hg,hne,he,hs⟩ := h N
  refine ⟨_,⟨hb ?_,⟨1,B,hg,Nat.zero_le _,rfl⟩⟩,hne⟩
  rw [Metric.mem_ball,Real.dist_eq]
  exact hn B A (fun x hx => ⟨hs x hx,he x⟩)

theorem sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : Poly k, Full P ∧ (∀ z : Fin k → ℂ, (∀ i, ‖z i‖ = 1) → atTorus P z ≠ 0) ∧
      (genuine P 0).WellFoundedOn (· < ·) ∧
      (∀ j : ℕ, derivedSet^[j+1] (genuine P 0) = genuine P (j+2)) ∧
      derivedSet^[k-1] (genuine P 0) = {matrixMeasure P (matrix (LinearMap.id : V k →ₗ[ℤ] V k))} ∧
      derivedSet^[k] (genuine P 0) = ∅ := by
  obtain ⟨u⟩ := exists_data (Fin k)
  refine ⟨u.P,u.full,u.torus,?_⟩
  simp_rw [genuine_data]
  exact ⟨values_well_ordered u,levels u,exact_height hk u⟩

theorem three_pointwise :
    ∃ P : Poly 3, Full P ∧ (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ = 1) → atTorus P z ≠ 0) ∧
      ∀ (r : ℕ) (A : MatrixAt 3 r) (j : ℕ),
        matrixMeasure P A ∈ derivedSet^[j+1] (genuine P 0) ↔ j+2 ≤ rank A := by
  obtain ⟨P,hP,hx,h⟩ := three_exact
  have e : genuine P 0 = values P 0 := by
    apply Set.Subset.antisymm (genuine_subset _ _)
    rintro _ ⟨r,A,hn,rfl⟩
    exact ⟨r,A,⟨0,hx _ (fun i => root_norm _)⟩,hn,rfl⟩
  exact ⟨P,hP,hx,by rw [e];exact h⟩

end Smyth.Limits
