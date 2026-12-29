import Smyth.Length.Linear

/-! # Passing to the singular endpoint in the sparse linear family -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def sampleAt (A : MatrixAt k r) (t : ℝ) (x : Torus r) :=
  Real.log ‖(k:ℂ) - (t:ℂ)*walk A x‖

def radial (A : MatrixAt k r) (t : ℝ) := ∫ x, sampleAt A t x

variable {t : ℝ} {A : MatrixAt k r}

lemma nonzero (hk : 0 < k) (ht : 0 ≤ t) (hu : t < 1) (x : Torus r) :
    (k:ℂ) - (t:ℂ)*walk A x ≠ 0 := by
  have hh : ‖(t:ℂ)*walk A x‖ < ‖(k:ℂ)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (bounded _ _) ht).trans_lt
      (mul_lt_of_lt_one_left (by positivity) hu)
  exact sub_ne_zero.mpr (fun he => hh.ne (congrArg norm he.symm))

lemma sample_cont (A : MatrixAt k r) (hk : 0 < k) (ht : 0 ≤ t) (hu : t < 1) :
    Continuous (sampleAt A t) := by
  unfold sampleAt
  exact Continuous.log (continuous_const.sub (continuous_const.mul (walk_cont A))).norm
    (fun x => norm_ne_zero_iff.mpr (nonzero hk ht hu x))

lemma relative_bound (A : MatrixAt k r) (ht : 0 ≤ t) (hu : t ≤ 1) (x : Torus r) :
    ‖evaluateAt (form k) A x‖ ≤ 2 * ‖(k:ℂ) - (t:ℂ)*walk A x‖ ∧
    ‖(k:ℂ) - (t:ℂ)*walk A x‖ ≤ 2 * (k:ℝ) := by
  have hw := bounded A x
  have h1 : ‖(t:ℂ)*walk A x‖ = t*‖walk A x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have h2 := norm_sub_norm_le (k:ℂ) ((t:ℂ)*walk A x)
  rw [Complex.norm_natCast,h1] at h2
  constructor
  · have h3 : ‖((t:ℂ)-1)*walk A x‖ = (1-t)*‖walk A x‖ := by
      rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu),neg_sub]
    rw [evaluate_form,show (k:ℂ)-walk A x =
      (k:ℂ)-(t:ℂ)*walk A x+((t:ℂ)-1)*walk A x by ring]
    apply (norm_add_le _ _).trans
    rw [h3];linarith
  · apply (norm_sub_le _ _).trans
    rw [h1,Complex.norm_natCast]
    linarith [mul_le_of_le_one_left (norm_nonneg (walk A x)) hu]

lemma sample_bound (hk : 0 < k) (ht : 0 ≤ t) (hu : t < 1) {x : Torus r}
    (hx : evaluateAt (form k) A x ≠ 0) :
    ‖sampleAt A t x‖ ≤ ‖Real.log ‖evaluateAt (form k) A x‖‖ + Real.log 2 + Real.log (2*k) := by
  obtain ⟨hl,hh⟩ := relative_bound A ht hu.le x
  have h₁ := Real.log_le_log (norm_pos_iff.mpr hx) hl
  have h₂ := Real.log_le_log (norm_pos_iff.mpr (nonzero hk ht hu x)) hh
  rw [Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr (nonzero hk ht hu x))] at h₁
  have h3 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h4 := Real.log_nonneg (show (1:ℝ) ≤ 2*k by
    have h5 : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith)
  rw [sampleAt,Real.norm_eq_abs,Real.norm_eq_abs]
  have hx' := neg_le_abs (Real.log ‖evaluateAt (form k) A x‖)
  have hx'' := abs_nonneg (Real.log ‖evaluateAt (form k) A x‖)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem endpoint (hk : 0 < k) (ha : Proper (form k) A) :
    Tendsto (radial A) (𝓝[<] 1) (𝓝 (matrixMeasure (form k) A)) := by
  let g := fun x => Real.log ‖evaluateAt (form k) A x‖
  let F := fun x => ‖g x‖ + Real.log 2 + Real.log (2*k)
  have hint : Integrable F :=
    (((Cut.log_integrable (form k) A).norm).add (integrable_const _)).add (integrable_const _)
  have hu : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 := Ioo_mem_nhdsLT zero_lt_one
  apply tendsto_integral_filter_of_dominated_convergence (F:=sampleAt A) (f:=g) F
    _ _ hint
  · filter_upwards [zero_null ha] with x hx
    have he : g x = sampleAt A 1 x := by simp [g,sampleAt,evaluate_form]
    rw [he]
    have hc : ContinuousAt (fun t : ℝ => sampleAt A t x) 1 := by
      unfold sampleAt
      apply ContinuousAt.log (by fun_prop)
      simpa [evaluate_form] using norm_ne_zero_iff.mpr hx
    exact hc.continuousWithinAt
  · exact hu.mono fun t h => (sample_cont A hk h.1.le h.2).aestronglyMeasurable
  · exact hu.mono fun t h => (zero_null ha).mono fun _ hx => sample_bound hk h.1.le h.2 hx

end Smyth.Length
