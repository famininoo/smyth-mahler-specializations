import Smyth.Limits.Truncation

/-!
# Uniform control of the logarithmic error

A continuous cutoff takes value zero at zero, in agreement with the
totalized real logarithm. The increments form an absolutely convergent
series in L¹ with one bound for all integral monomial substitutions.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

namespace Cut

def approx (P : Poly k) (A : MatrixAt k r) (j : ℕ) (x : Torus r) : ℝ :=
  value P.support.card j ‖evaluateAt P A x‖

def inc (P : Poly k) (A : MatrixAt k r) (j : ℕ) (x : Torus r) : ℝ :=
  approx P A (j+1) x - approx P A j x

lemma approx_int (P : Poly k) (A : MatrixAt k r) (j : ℕ) : Integrable (approx P A j) :=
  ((continuous _ _).comp (eval_cont P A).norm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma inc_int (P : Poly k) (A : MatrixAt k r) (j : ℕ) : Integrable (inc P A j) :=
  (approx_int P A (j+1)).sub (approx_int P A j)

lemma increment (P : Poly k) (A : MatrixAt k r) (j : ℕ) :
    (∫ x, ‖inc P A j x‖) ≤ error P.support.card j := by
  let d := P.support.card
  have h₀ := height_nonneg d j
  have h₁ := height_nonneg d (j+1)
  by_cases ha : Proper P A
  · let E := sublevel (evaluateAt P A) (scaleAt d j)
    have hE : MeasurableSet E := measurableSet_lt (eval_cont P A).norm.measurable measurable_const
    let H := height d (j+1) + height d j
    have h : ∀ x, ‖inc P A j x‖ ≤ E.indicator (fun _ => H) x := by
      intro x
      by_cases he : x ∈ E
      · rw [Set.indicator_of_mem he,inc,Real.norm_eq_abs]
        have hx : ‖evaluateAt P A x‖ ≤ 1 := le_trans (le_of_lt he) (le_one d j)
        exact (abs_sub _ _).trans (add_le_add (bound (norm_nonneg _) hx) (bound (norm_nonneg _) hx))
      · have hu : scaleAt d j ≤ ‖evaluateAt P A x‖ := le_of_not_gt he
        rw [Set.indicator_of_notMem he,inc,approx,approx,agrees hu,
          agrees ((decreases d j).trans hu),sub_self,norm_zero]
    refine (integral_mono (inc_int P A j).norm ((integrable_const H).indicator hE) h).trans ?_
    rw [integral_indicator_const H hE,smul_eq_mul,mul_comm]
    have he : volume.real E ≤ (d:ℝ) / 2^j := by
      simpa only [E,d,scaleAt,Nat.cast_pow,Nat.cast_ofNat] using
        (uniform_small ha (N:=2^j) (by positivity))
    exact mul_le_mul_of_nonneg_left he (add_nonneg h₁ h₀)
  · have hz : ∀ x, evaluateAt P A x = 0 := not_exists_not.mp ha
    simpa [inc,approx,hz,zero] using error_nonneg P.support.card j

lemma telescope (P : Poly k) (A : MatrixAt k r) (N : ℕ) (x : Torus r) :
    (∑' i : ℕ, inc P A (i+N) x) =
      Real.log ‖evaluateAt P A x‖ - approx P A N x := by
  obtain ⟨b,hb⟩ := eventually_atTop.1
    (eventually_agrees P.support.card (norm_nonneg (evaluateAt P A x)))
  have e (i) (hi : b ≤ i) : approx P A i x = Real.log ‖evaluateAt P A x‖ := hb i hi
  have hz (i) (hi : i ∉ range b) : inc P A (i+N) x = 0 := by
    simp only [mem_range,not_lt] at hi
    rw [inc,e _ (by omega),e _ (by omega),sub_self]
  rw [tsum_eq_sum hz]
  have h := Finset.sum_range_sub (fun i => approx P A (i+N) x) b
  simpa only [inc,show ∀ i : ℕ, i+1+N=i+N+1 by intro i;omega,zero_add,e (b+N) (by omega)] using h

lemma abs_sum_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (hf : Measurable f) {g : ℕ → X → ℝ}
    (hg : ∀ n, Integrable (g n) μ)
    (hs : Summable fun i => ∫ x, ‖g i x‖ ∂μ)
    (he : ∀ x, (∑' i, g i x) = f x) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable,?_⟩
  change (∫⁻ a, ‖f a‖ₑ ∂μ) < ⊤
  refine lt_of_le_of_lt (lintegral_mono (g:=fun a => ∑' i, ‖g i a‖ₑ)
    (fun a => by rw [← he];exact enorm_tsum_le_tsum_enorm)) ?_
  rw [lintegral_tsum (fun n => (hg n).aestronglyMeasurable.enorm)]
  have aux (i : ℕ) : ∫⁻ a, ‖g i a‖ₑ ∂μ = ‖∫ a, ‖g i a‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hg i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun a => abs_nonneg (g i a)))]
    simp only [coe_nnnorm,Real.norm_eq_abs]
  rw [funext aux,lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)

lemma sum_bound (P : Poly k) (A : MatrixAt k r) (N : ℕ) :
    Summable fun i : ℕ => ∫ x, ‖inc P A (i+N) x‖ :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun i => increment P A (i+N)) ((summable_nat_add_iff N).mpr (summable_error _))

theorem log_integrable (P : Poly k) (A : MatrixAt k r) :
    Integrable (fun x => Real.log ‖evaluateAt P A x‖) := by
  have h := abs_sum_integrable (fun x => Real.log ‖evaluateAt P A x‖ - approx P A 0 x)
    ((eval_cont P A).norm.measurable.log.sub
      ((continuous _ _).comp (eval_cont P A).norm).measurable)
    (fun i => inc_int P A (i+0)) (sum_bound P A 0) (telescope P A 0)
  simpa only [Pi.add_def,sub_add_cancel] using h.add (approx_int P A 0)

theorem tail (P : Poly k) (A : MatrixAt k r) (N : ℕ) :
    |matrixMeasure P A - ∫ x, approx P A N x| ≤ ∑' i, error P.support.card (i+N) := by
  change |(∫ x, Real.log ‖evaluateAt P A x‖) - ∫ x, approx P A N x| ≤ _
  rw [← integral_sub (log_integrable P A) (approx_int P A N)]
  simp_rw [← telescope P A N]
  rw [← integral_tsum_of_summable_integral_norm (fun i => inc_int P A (i+N)) (sum_bound P A N),
    ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded
    ((summable_nat_add_iff N).mpr (summable_error P.support.card)).hasSum
    (fun i => (norm_integral_le_integral_norm _).trans (increment P A (i+N)))

end Cut
end Smyth.Limits
