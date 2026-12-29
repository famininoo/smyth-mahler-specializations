import Smyth.Limits.Integral
import Smyth.Limits.Approximate

/-!
# Uniform two-matrix approximation and the rank bound

For a fixed integral polynomial P one finite set of relations controls
the difference for *any* pair of monomial substitutions. In particular
we do not need a common target dimension or a bound on the exponents.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

namespace Cut

def observable (P : Poly k) (N : ℕ) : C(Torus k, ℂ) where
  toFun t := (value P.support.card N ‖evaluate P t‖ : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp ((continuous _ _).comp (evaluate_cont P).norm)

theorem mean_observable (P : Poly k) (A : MatrixAt k r) (N : ℕ) :
    mean (observable P N) A = Complex.ofReal (∫ x, approx P A N x) := by
  rw [← integral_complex_ofReal];rfl

end Cut

theorem two_matrix (P : Poly k) : Uniform P := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add (Cut.error P.support.card)).eventually
    (gt_mem_nhds he)).exists
  obtain ⟨S,hS⟩ := continuous_test (Cut.observable P N) he
  refine ⟨S,?_⟩
  intro r s A B h
  have hmid := hS A B h
  rw [Cut.mean_observable,Cut.mean_observable,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hmid
  have h₁ := (Cut.tail P A N).trans_lt hN
  have h₂ := (Cut.tail P B N).trans_lt hN
  apply abs_lt.mpr
  obtain ⟨hl,hr⟩ := abs_lt.mp hmid
  obtain ⟨h₁l,h₁r⟩ := abs_lt.mp h₁
  obtain ⟨h₂l,h₂r⟩ := abs_lt.mp h₂
  constructor <;> linarith

/-- A uniform form expressed using the shortest differing relation. -/
theorem uniform_length (P : Poly k) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {r s : ℕ} (A : MatrixAt k r) (B : MatrixAt k s),
      (∀ x : V k, len x ≤ N → (imageVec A x = 0 ↔ imageVec B x = 0)) →
      |matrixMeasure P A - matrixMeasure P B| < ε := by
  obtain ⟨S,hS⟩ := two_matrix P ε hε
  exact ⟨S.sup len,fun {_ _} A B h => hS A B (fun x hx => h x (le_sup (f:=len) hx))⟩

/-- If the shortest nonzero relation tends to infinity, the measures
converge to the unrestricted measure. The number of rows may vary. -/
theorem lawton (P : Poly k) {r : ℕ → ℕ} (A : ∀ n, MatrixAt k (r n))
    (h : ∀ b : ℕ, ∀ᶠ n in atTop, ∀ x : V k, len x ≤ b → Hit (A n) x → x = 0) :
    Tendsto (fun n => matrixMeasure P (A n)) atTop
      (𝓝 (matrixMeasure P (RelSpace.matrix (LinearMap.id : V k →ₗ[ℤ] V k)))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨b,hb⟩ := uniform_length P ε he
  filter_upwards [h b] with n hn
  rw [Real.dist_eq]
  apply hb
  intro x hx
  change Hit (A n) x ↔ SHNF.act (RelSpace.matrix LinearMap.id) x = 0
  rw [RelSpace.act_matrix]
  exact ⟨hn x hx,fun he => by rw [show x = 0 from he];exact hit_zero _⟩

theorem rank_bound (P : Poly k) (n : ℕ) :
    derivedSet (values P n) ⊆ values P (max 2 (n+1)) := (two_matrix P).bound _

theorem iterated_bound (P : Poly k) (j : ℕ) :
    derivedSet^[j+1] (values P 0) ⊆ values P (j+2) := by
  induction j with
  | zero => exact rank_bound P 0
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (derivedSet_mono _ _ ih).trans (by
      simpa only [max_eq_right (show 2 ≤ j+2+1 by omega)] using rank_bound P (j+2))

theorem finite_height (P : Poly k) (hk : 1 ≤ k) :
    derivedSet^[k] (values P 0) = ∅ := by
  have h := iterated_bound P (k-1)
  rw [show k-1+1=k by omega,show k-1+2=k+1 by omega,(two_matrix P).image (k+1),empty] at h
  exact Set.eq_empty_of_subset_empty h

end Smyth.Limits
