import Smyth.Limits.Expansion
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform truncation of the logarithm, including identically zero restrictions -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

namespace Cut
open Real

def scaleAt (d j : ℕ) := radius d (2^j)
def height (d j : ℕ) : ℝ := ((exponent d:ℝ) * log 2) * (j+1:ℝ)
def value (d j : ℕ) (t : ℝ) : ℝ :=
  log (max (scaleAt d j) t) * min 1 (t / scaleAt d j)

lemma exponent_pos (d : ℕ) : 0 < exponent d := by
  cases d <;> simp [exponent]

lemma pos (d j : ℕ) : 0 < scaleAt d j := by unfold scaleAt radius;positivity

lemma le_one (d j : ℕ) : scaleAt d j ≤ 1 := radius_le (by positivity) _

lemma decreases (d j : ℕ) : scaleAt d (j+1) ≤ scaleAt d j := by
  unfold scaleAt radius
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by gcongr <;> norm_num) _

lemma log_scale (d j : ℕ) : log (scaleAt d j) = -height d j := by
  unfold scaleAt radius height
  push_cast
  rw [one_div,log_inv,Real.log_pow,log_mul (by norm_num) (by positivity),Real.log_pow]
  ring

lemma height_nonneg (d j : ℕ) : 0 ≤ height d j :=
  mul_nonneg (mul_nonneg (by positivity) (log_nonneg (by norm_num))) (by positivity)

lemma continuous (d j : ℕ) : Continuous (value d j) := by
  unfold value
  exact ((continuous_const.max continuous_id).log
    (fun _ => (lt_of_lt_of_le (pos d j) (le_max_left _ _)).ne')).mul
      (continuous_const.min (continuous_id.div_const _))

lemma zero (d j : ℕ) : value d j 0 = 0 := by simp [value]

lemma agrees {d j : ℕ} {t : ℝ} (h : scaleAt d j ≤ t) : value d j t = log t := by
  rw [value,max_eq_right h,min_eq_left ((one_le_div (pos _ _)).mpr h),mul_one]

lemma bound {d j : ℕ} {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |value d j t| ≤ height d j := by
  have hp : 0 < max (scaleAt d j) t := lt_of_lt_of_le (pos _ _) (le_max_left _ _)
  have hlo : -height d j ≤ log (max (scaleAt d j) t) := by
    rw [← log_scale];exact log_le_log (pos _ _) (le_max_left _ _)
  have hhi := log_nonpos hp.le (max_le (le_one _ _) hu)
  rw [value,abs_mul,abs_of_nonpos hhi,abs_of_nonneg (le_min zero_le_one
    (div_nonneg ht (pos d j).le))]
  exact (mul_le_of_le_one_right (neg_nonneg.mpr hhi) (min_le_left _ _)).trans
    (neg_le.mp (by simpa using hlo))

lemma eventually_agrees (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ j in atTop, value d j t = log t := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp [zero]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [eventually_ge_atTop j] with m hm
  apply agrees
  apply le_trans _ hj.le
  rw [one_div,inv_pow,← one_div]
  unfold scaleAt radius
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  have hd := exponent_pos d
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans
    (le_trans (by linarith [show (0:ℝ) ≤ 2^m by positivity] : (2:ℝ)^m ≤ 2 * 2^m)
      (le_self_pow₀ (by have hh := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=m); linarith) hd.ne'))

def delta (d j : ℕ) (t : ℝ) := value d (j+1) t - value d j t

def error (d j : ℕ) : ℝ := (height d (j+1)+height d j) * ((d:ℝ) / 2^j)

lemma error_nonneg (d j : ℕ) : 0 ≤ error d j :=
  mul_nonneg (add_nonneg (height_nonneg _ _) (height_nonneg _ _)) (by positivity)

lemma summable_error (d : ℕ) : Summable (error d) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)
  have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply Summable.congr (((h.mul_left 2).add (g.mul_left 3)).mul_left
    ((exponent d:ℝ) * log 2 * d))
  intro j
  simp only [error,height,Nat.cast_add,Nat.cast_one,pow_one,one_div,inv_pow]
  ring

end Cut
end Smyth.Limits
