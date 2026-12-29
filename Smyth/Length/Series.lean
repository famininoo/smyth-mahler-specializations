import Smyth.Length.Radial

/-! # Abel expansion via the return probabilities of the monomials -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def stepTerm (A : MatrixAt k r) (t : ℝ) (d : ℕ) (x : Torus r) :=
  (((t:ℂ) * walk A x / (k:ℂ))^d / (d:ℂ)).re

def coefficient (A : MatrixAt k r) (d : ℕ) := active (fun _ => 1) A k d

variable {t : ℝ}

lemma ratio (A : MatrixAt k r) (ht : 0 ≤ t) (x : Torus r) :
    ‖(t:ℂ) * walk A x / (k:ℂ)‖ ≤ t := by
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,Complex.norm_natCast,
    mul_div_assoc]
  apply mul_le_of_le_one_right ht
  exact div_le_one_of_le₀ (bounded A x) (by positivity)

lemma geo_bound (A : MatrixAt k r) (ht : 0 ≤ t) (d : ℕ) (x : Torus r) :
    ‖stepTerm A t d x‖ ≤ t^d := by
  rw [stepTerm,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  by_cases hd : d=0
  · simp [hd]
  rw [norm_div,Complex.norm_natCast,norm_pow]
  exact (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (ratio A ht x) _)

lemma term_int (A : MatrixAt k r) (t : ℝ) (d : ℕ) : Integrable (stepTerm A t d) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold stepTerm
  fun_prop

lemma term_value (A : MatrixAt k r) (t : ℝ) (d : ℕ) :
    (∫ x, stepTerm A t d x) = t^d * coefficient A d := by
  rw [coefficient,← signal_integral,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  rw [stepTerm,mul_div_assoc,mul_pow,mul_div_assoc,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

lemma total (A : MatrixAt k r) (hk : 0 < k) (ht : 0 ≤ t) (hu : t < 1) (x : Torus r) :
    (∑' d : ℕ, stepTerm A t d x) = Real.log k - sampleAt A t x := by
  have h := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log ((ratio A ht x).trans_lt hu))).tsum_eq
  have hc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h₁ := nonzero (A:=A) hk ht hu x
  rw [Complex.neg_re,Complex.log_re,
    show (1:ℂ) - t * walk A x / k = ((k:ℂ) - t * walk A x) / k by
      rw [sub_div,div_self hc],
    norm_div,Real.log_div (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr hc),
    Complex.norm_natCast,neg_sub] at h
  exact h

theorem generating (A : MatrixAt k r) (hk : 0 < k) (ht : 0 ≤ t) (hu : t < 1) :
    HasSum (fun d : ℕ => t^d * coefficient A d) (Real.log k - radial A t) := by
  have hh (d : ℕ) : (∫ x, ‖stepTerm A t d x‖) ≤ t^d := by
    have e := integral_mono (term_int A t d).norm (integrable_const (t^d))
      (geo_bound A ht d)
    simpa using e
  have h := hasSum_integral_of_summable_integral_norm (term_int A t)
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hh
      (summable_geometric_of_lt_one ht hu))
  simp_rw [total A hk ht hu,term_value] at h
  rw [integral_sub (integrable_const _) ((sample_cont A hk ht hu).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),integral_const] at h
  simpa [radial] using h

end Smyth.Length
