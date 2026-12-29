import Smyth.Spectral.Character
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
A finite Fourier expansion of a monomial Mahler measure with an
explicit error. Power sums are finite throughout the integral argument.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset Smyth.Many
namespace Smyth.Spec

lemma taylor_sign (z : ℂ) (e : ℕ) :
    (Complex.logTaylor e (-z)).re = -∑ d ∈ range e, (z^d / d).re := by
  rw [Complex.logTaylor,Complex.re_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [pow_succ',mul_assoc,←mul_pow,neg_one_mul (-z),neg_neg,neg_one_mul,neg_div,Complex.neg_re]

lemma taylor_bound {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) (hr : r ≤ 1/2)
    {e : ℕ} (he : 0 < e) :
    |Real.log ‖1-z‖ + ∑ d ∈ range e, (z^d / d).re| ≤ 2 * r^e := by
  cases e with
  | zero => omega
  | succ n =>
    have hz : ‖-z‖ < 1 := by rw [norm_neg]; linarith
    have ha := Complex.norm_log_sub_logTaylor_le n hz
    rw [norm_neg] at ha
    have hb : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖z‖)]
      linarith
    have eq : Real.log ‖1-z‖ + (∑ d ∈ range (n+1), (z^d / d).re) =
        (Complex.log (1 + -z) - Complex.logTaylor (n+1) (-z)).re := by
      rw [Complex.sub_re,taylor_sign,Complex.log_re,sub_neg_eq_add,sub_eq_add_neg (1:ℂ)]
    rw [eq]
    refine (Complex.abs_re_le_norm _).trans (ha.trans ?_)
    have hhalf : 0 < 1-‖z‖ := by linarith
    apply le_trans (div_le_self (by positivity)
      (by simp : (1:ℝ) ≤ (n:ℝ)+1))
    rw [mul_comm 2]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _) hb
      (inv_nonneg.mpr (by linarith)) (pow_nonneg ((norm_nonneg _).trans h) _)

variable {κ α : Type} [Fintype κ] [Fintype α]
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

def sample (a : α → ℕ) (v : α → Vec κ) (C : ℕ) (x : κ → U) : ℝ :=
  Real.log ‖(C:ℂ) - signal a v x‖

def value (a : α → ℕ) (v : α → Vec κ) (C : ℕ) : ℝ :=
  ∫ x, sample a v C x

lemma sample_integrable {a : α → ℕ} (v : α → Vec κ) {C : ℕ}
    (hc : ∑ i, a i < C) : Integrable (sample a v C) := by
  have h (x : κ → U) : ‖(C:ℂ)-signal a v x‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have hb := signal_bound a v x
    rw [←he, Complex.norm_natCast] at hb
    exact hc.not_ge (by exact_mod_cast hb)
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact Continuous.log (continuous_const.sub (signal_cont _ _)).norm h

lemma sample_eq (a : α → ℕ) (v : α → Vec κ) {C : ℕ}
    (hc : ∑ i, a i < C) (x : κ → U) :
    sample a v C x = Real.log C + Real.log ‖1 - signal a v x / C‖ := by
  have hp : 0 < C := by omega
  have hb : ‖signal a v x / C‖ < 1 := by
    rw [norm_div,Complex.norm_natCast]
    apply (div_lt_one (by positivity : (0:ℝ) < C)).mpr
    exact (signal_bound _ _ _).trans_lt (by exact_mod_cast hc)
  have hz : ‖1 - signal a v x / C‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    rw [←h,norm_one] at hb
    exact (lt_irrefl _ hb)
  have eq : (C:ℂ) - signal a v x = C * (1 - signal a v x / C) := by
    have hne : (C:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp
  unfold sample
  rw [eq,norm_mul,Complex.norm_natCast,Real.log_mul (by positivity) hz]

theorem approximate {a : α → ℕ} (v : α → Vec κ) {C : ℕ}
    (hc : ∑ i, a i < C) {r : ℝ}
    (h : (∑ i, a i : ℕ) / (C:ℝ) ≤ r) (hr : r ≤ 1/2)
    {e : ℕ} (he : 0 < e) :
    |value a v C - Real.log C + ∑ d ∈ range e, active a v C d| ≤ 2 * r^e := by
  let F (x : κ → U) := sample a v C x - Real.log C +
    ∑ d ∈ range e, ((signal a v x / C)^d / d).re
  have hf (x : κ → U) : ‖F x‖ ≤ 2 * r^e := by
    rw [Real.norm_eq_abs]
    unfold F
    rw [sample_eq _ _ hc,add_sub_cancel_left]
    apply taylor_bound _ hr he
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (signal_bound _ _ _) (by positivity)).trans h
  have hc' (d : ℕ) : Integrable (fun x => ((signal a v x / C)^d / d).re) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  have heq : (∫ x, F x) = value a v C - Real.log C + ∑ d ∈ range e, active a v C d := by
    unfold F
    have hsub : Integrable (fun x => sample a v C x - Real.log C) :=
      (sample_integrable v hc).sub (integrable_const _)
    rw [integral_add hsub (integrable_finsetSum _ (fun i _ => hc' i)),
      integral_sub (sample_integrable v hc) (integrable_const _),
      integral_finsetSum _ (fun i _ => hc' i)]
    simp only [signal_integral]
    simp [value]
  rw [←heq,←Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=volume) (f:=F) (Filter.Eventually.of_forall hf)

end Smyth.Spec
