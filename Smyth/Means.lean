import Smyth.Rate
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Circle averages of the two types of factors

The direction is allowed to have negative exponents.  Only the unit circle
is used for Laurent monomials, and the integrands are continuous there.
-/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth

open Metric Real

def avg (f : ℂ → ℂ) : ℝ :=
  circleAverage (fun z => Real.log ‖f z‖) 0 1

def Good (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ContinuousAt f z ∧ f z ≠ 0

lemma on_unit {z : ℂ} (h : z ∈ sphere (0:ℂ) |(1:ℝ)|) : ‖z‖ = 1 := by
  simpa [mem_sphere_zero_iff_norm] using h

lemma nz {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (by rw [h];norm_num)

variable {f g : ℂ → ℂ} {N p a b : ℕ}

lemma avg_congr (h : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = ‖g z‖) : avg f = avg g :=
  circleAverage_congr_sphere (fun z hz => congrArg Real.log (h z (on_unit hz)))

lemma avg_inv (f : ℂ → ℂ) : avg (fun z => f z⁻¹) = avg f :=
  circleAverage_zero_one_congr_inv (f:=fun z => Real.log ‖f z‖)

lemma Good.integrable (h : Good f) :
    CircleIntegrable (fun z => Real.log ‖f z‖) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  intro z hz
  obtain ⟨hc,hne⟩ := h z (on_unit hz)
  exact (hc.norm.log (norm_ne_zero_iff.mpr hne)).continuousWithinAt

lemma Good.mul (hf : Good f) (hg : Good g) : Good (fun z => f z * g z) :=
  fun z hz => ⟨(hf z hz).1.mul (hg z hz).1,mul_ne_zero (hf z hz).2 (hg z hz).2⟩

lemma avg_mul (hf : Good f) (hg : Good g) :
    avg (fun z => f z * g z) = avg f + avg g := by
  refine Eq.trans ?_ (circleAverage_fun_add hf.integrable hg.integrable)
  apply circleAverage_congr_sphere
  intro z hz
  dsimp only
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (hf z (on_unit hz)).2)
    (norm_ne_zero_iff.mpr (hg z (on_unit hz)).2)]

def coeff (N p : ℕ) (x y : ℂ) : ℂ := N - (x + p*y)

def dir (N p : ℕ) (u v : ℤ) (z : ℂ) : ℂ := coeff N p (z^u) (z^v)

lemma coeff_ne (hN : p+1 < N) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    coeff N p x y ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have h := norm_add_le x (p*y)
  rw [← e,Complex.norm_natCast,norm_mul,Complex.norm_natCast] at h
  have hN' : (p:ℝ)+1 < N := by exact_mod_cast hN
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) p) hy]

lemma good_dir (hN : p+1 < N) (u v : ℤ) : Good (dir N p u v) := by
  intro z hz
  have hn := nz hz
  constructor
  · unfold dir coeff
    fun_prop (disch := simp [hn])
  · exact coeff_ne hN (by simp [norm_zpow,hz]) (by simp [norm_zpow,hz])

lemma avg_disk (ha : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hn : ∀ z : ℂ, ‖z‖ ≤ 1 → f z ≠ 0) : avg f = Real.log ‖f 0‖ := by
  have h : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|) := by simpa using ha
  exact h.circleAverage_log_norm_of_ne_zero (fun z hz =>
    hn z (by simpa [mem_closedBall_zero_iff] using hz))

lemma avg_nonneg (hN : p+1 < N) (a b : ℕ) :
    avg (dir N p a b) = Real.log ‖coeff N p ((0:ℂ)^a) ((0:ℂ)^b)‖ := by
  unfold dir
  simp only [zpow_natCast]
  apply avg_disk
  · intro z _
    unfold coeff
    fun_prop
  · intro z hz
    apply coeff_ne hN
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz

lemma avg_pos_pos (hN : p+1 < N) (ha : 0 < a) (hb : 0 < b) :
    avg (dir N p a b) = Real.log (N:ℝ) := by
  rw [avg_nonneg hN,zero_pow ha.ne',zero_pow hb.ne']
  simp [coeff]

lemma avg_pos_neg (N p a b : ℕ) :
    avg (dir N p a (-(b:ℤ))) = (tri ℂ N p a b).logMahlerMeasure := by
  change avg _ = avg (fun z => (tri ℂ N p a b).eval z)
  apply avg_congr
  intro z hz
  have hn := nz hz
  have he : (tri ℂ N p a b).eval z = -(z^b * dir N p a (-(b:ℤ)) z) := by
    rw [tri_eval,dir,coeff,zpow_natCast,zpow_neg,zpow_natCast,pow_add]
    field_simp
    ring
  rw [he,norm_neg,norm_mul,norm_pow,hz,one_pow,one_mul]

lemma avg_neg (N p : ℕ) (u v : ℤ) : avg (dir N p (-u) (-v)) = avg (dir N p u v) := by
  rw [← avg_inv (dir N p u v)]
  apply avg_congr
  intro z _
  simp [dir,zpow_neg]

end Smyth
