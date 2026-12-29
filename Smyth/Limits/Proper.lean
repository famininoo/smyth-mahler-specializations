import Smyth.Limits.Uniform
import Smyth.Limits.Example

/-!
# Removing identically zero specializations

The logarithmic measure set in Smyth's paper excludes the zero
polynomial. We distinguish it from a nonzero specialization of measure
zero by grouping the original integer coefficients.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

open RelSpace

variable {P : Poly k} {A : MatrixAt k r} {B : MatrixAt k s} {n : ℕ}

lemma grouped_zero (h : ¬ Proper P A) {v : V r} (hv : v ∈ freqSet P A) :
    grouped P A v = 0 := by
  by_contra hz
  have hv' : 1 ≤ ‖(grouped P A v:ℂ)‖ := by
    rw [Complex.norm_intCast]
    have e : (1:ℤ) ≤ |grouped P A v| := by have := abs_pos.mpr hz;omega
    exact_mod_cast e
  let N := P.support.card + 1
  have hn : 0 < N := Nat.succ_pos _
  have he := small P.support.card (S:=freqSet P A)
    (c:=fun i => (grouped P A i:ℂ)) card_image_le hv hv' hn
  rw [← grouped_sum] at he
  have hh : sublevel (evaluateAt P A) (radius P.support.card N) = Set.univ := by
    have hx : ∀ x, evaluateAt P A x = 0 := not_exists_not.mp h
    refine Set.eq_univ_of_forall fun x => ?_
    change ‖evaluateAt P A x‖ < _
    rw [hx,norm_zero]
    unfold radius
    positivity
  have hlt : (P.support.card:ℝ)/N < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self _)
  exact hlt.not_ge (by simpa [hh,measureReal_def] using he)

lemma vanishes_mono (h : ¬ Proper P A) (hsub : ∀ x, Hit A x → Hit B x) :
    ¬ Proper P B := by
  rintro ⟨x,hx⟩
  apply hx
  have hs : ∀ d ∈ P.support, freq A d ∈ freqSet P A :=
    fun _ hd => mem_image_of_mem (freq A) hd
  rw [evaluateAt,expand]
  simp_rw [wave_compose]
  rw [← sum_fiberwise_of_maps_to hs (fun d =>
    ((P.coeff d:ℤ):ℂ) * wave (imageVec B (powers d)) x)]
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨d,_,hd⟩ := mem_image.mp hv
  have he : ∀ e ∈ P.support.filter (fun e => freq A e = v), freq B e = freq B d := by
    intro e hem
    have hh : SHNF.act A (powers e - powers d) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact (mem_filter.mp hem).2.trans hd.symm
    have hi : SHNF.act B (powers e - powers d) = 0 := hsub _ hh
    rw [map_sub,sub_eq_zero] at hi
    exact hi
  change ∑ e ∈ P.support with freq A e = v, ((P.coeff e:ℤ):ℂ) * wave (freq B e) x = 0
  trans (grouped P A v:ℂ) * wave (freq B d) x
  · simp only [grouped,Int.cast_sum,sum_mul]
    exact sum_congr rfl fun e hem => by rw [he e hem]
  · rw [grouped_zero h hv,Int.cast_zero,zero_mul]

lemma zero_measure (h : ¬ Proper P A) : matrixMeasure P A = 0 := by
  have he : ∀ x, evaluateAt P A x = 0 := not_exists_not.mp h
  change (∫ x, Real.log ‖evaluateAt P A x‖) = 0
  simp [he]

/-- The genuine specialization values at or above a given rank. -/
def genuine (P : Poly k) (n : ℕ) : Set ℝ :=
  {y | ∃ r : ℕ, ∃ A : MatrixAt k r, Proper P A ∧ n ≤ rank A ∧ matrixMeasure P A = y}

theorem genuine_subset (P : Poly k) (n : ℕ) : genuine P n ⊆ values P n := by
  rintro _ ⟨r,A,_,hr,h⟩
  exact ⟨r,A,hr,h⟩

theorem genuine_bound (P : Poly k) (n : ℕ) :
    derivedSet (values P n) ⊆ genuine P (max 2 (n+1)) := by
  rw [(two_matrix P).image]
  intro y hy
  obtain ⟨K,L,hn,hp,hl,hk,hne⟩ := (two_matrix P).tests.accumulation hy
  have h : Proper P K.chart := by
    by_contra h
    have hh : ¬ Proper P L.chart := vanishes_mono h (fun x hx => by
      rw [hit_chart] at hx ⊢
      exact hl.le hx)
    exact hne (((zero_measure hh).trans (zero_measure h).symm).trans hk)
  exact ⟨_,K.chart,h,by rw [← dim_rank,chart_kernel]; have := strict hl;omega,hk⟩

theorem genuine_closed (P : Poly k) (n : ℕ) : IsClosed (genuine P n) := by
  apply (isClosed_iff_derivedSet_subset _).mpr
  intro x hx
  obtain ⟨r,A,hA,hr,he⟩ := genuine_bound P n (derivedSet_mono _ _ (genuine_subset P n) hx)
  exact ⟨r,A,hA,by omega,he⟩

theorem genuine_upper (P : Poly k) (j : ℕ) :
    derivedSet^[j+1] (genuine P 0) ⊆ genuine P (j+2) := by
  induction j with
  | zero => exact (derivedSet_mono _ _ (genuine_subset P 0)).trans (genuine_bound P 0)
  | succ j ih =>
    refine (show derivedSet^[j+1+1] (genuine P 0) = derivedSet (derivedSet^[j+1] (genuine P 0))
      from Function.iterate_succ_apply' _ _ _).subset.trans ?_
    have he := derivedSet_mono _ _ (ih.trans (genuine_subset _ _))
    exact he.trans (by simpa only [max_eq_right (show 2 ≤ j+2+1 by omega)] using genuine_bound P (j+2))

theorem genuine_height (P : Poly k) (hk : 1 ≤ k) : derivedSet^[k] (genuine P 0) = ∅ := by
  have h := (genuine_upper P (k-1)).trans (genuine_subset P _)
  rw [show k-1+1=k by omega,show k-1+2=k+1 by omega,(two_matrix P).image (k+1),empty] at h
  exact Set.eq_empty_of_subset_empty h

theorem genuine_data (u : Data (Fin k)) (n : ℕ) : genuine u.P n = values u.P n := by
  apply Set.Subset.antisymm (genuine_subset _ _)
  rintro _ ⟨r,A,hn,rfl⟩
  exact ⟨r,A,⟨0,u.torus _ (fun i => root_norm _)⟩,hn,rfl⟩

end Smyth.Limits
