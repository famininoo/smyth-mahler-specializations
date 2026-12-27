import Smyth.Means
/-!
# The two-variable witness, including all degenerate directions

The Laurent factors are multiplied by Y to give an ordinary polynomial.
Here all integrals are normalized circle averages, logarithms are natural.
-/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth


def F (x y : ℂ) : ℂ := (4-x-2*y)*(8*y-x*y-2)

def atLine (u v : ℤ) : ℝ := avg (fun z => F (z^u) (z^v))

def fullIntegral : ℝ :=
  Real.circleAverage (fun x => avg (F x)) 0 1

lemma F_norm {y : ℂ} (hy : ‖y‖ = 1) (x : ℂ) :
    ‖F x y‖ = ‖coeff 4 2 x y * coeff 8 2 x y⁻¹‖ := by
  have h := nz hy
  have e : F x y = y * (coeff 4 2 x y * coeff 8 2 x y⁻¹) := by
    unfold F coeff
    push_cast
    field_simp
    ring
  rw [e,norm_mul,hy,one_mul]

theorem F_ne {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : F x y ≠ 0 := by
  rw [← norm_ne_zero_iff,F_norm hy]
  exact norm_ne_zero_iff.mpr (mul_ne_zero
    (coeff_ne (by decide : 2+1 < 4) hx.le hy.le)
    (coeff_ne (by decide : 2+1 < 8) hx.le (by simp [hy])))

theorem line_add (u v : ℤ) :
    atLine u v = avg (dir 4 2 u v) + avg (dir 8 2 u (-v)) := by
  rw [← avg_mul (good_dir (by decide) _ _) (good_dir (by decide) _ _)]
  apply avg_congr
  intro z hz
  rw [F_norm (by simp [norm_zpow,hz] : ‖z^v‖ = 1)]
  simp [dir,zpow_neg]

lemma at_origin : atLine 0 0 = Real.log 5 := by
  unfold atLine avg
  simp only [zpow_zero,Real.circleAverage_const]
  norm_num [F]

lemma at_x : atLine 1 0 = Real.log 12 := by
  have h (N : ℕ) (hn : 2+1<N) :
      avg (dir N 2 1 0) = Real.log ‖coeff N 2 0 1‖ := by
    simpa using avg_nonneg hn 1 0
  rw [line_add,neg_zero,h 4 (by decide),h 8 (by decide)]
  norm_num [coeff]
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

lemma at_y : atLine 0 1 = Real.log 21 := by
  have h (N : ℕ) (hn : 2+1<N) :
      avg (dir N 2 0 1) = Real.log ‖coeff N 2 1 0‖ := by
    simpa using avg_nonneg hn 0 1
  have he := avg_neg 8 2 0 1
  rw [neg_zero] at he
  rw [line_add,he,h 4 (by decide),h 8 (by decide)]
  norm_num [coeff]
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

lemma avg_slice {x : ℂ} (hx : ‖x‖ = 1) : avg (F x) =
    Real.log ‖coeff 4 2 x 0‖ + Real.log ‖coeff 8 2 x 0‖ := by
  have hg (N : ℕ) (hn : 2+1<N) : Good (coeff N 2 x) := by
    intro y hy
    refine ⟨?_,coeff_ne hn hx.le hy.le⟩
    unfold coeff
    fun_prop
  have hv : Good (fun y => coeff 8 2 x y⁻¹) := by
    intro y hy
    have h := hg 8 (by decide) y⁻¹ (by simp [hy])
    exact ⟨h.1.comp (continuousAt_inv₀ (nz hy)),h.2⟩
  have hd (N : ℕ) (hn : 2+1<N) : avg (coeff N 2 x) = Real.log ‖coeff N 2 x 0‖ := by
    apply avg_disk
    · intro z _
      unfold coeff
      fun_prop
    · exact fun _ hy => coeff_ne hn hx.le hy
  refine (avg_congr (g:=fun y => coeff 4 2 x y * coeff 8 2 x y⁻¹)
    (fun y hy => F_norm hy x)).trans ?_
  rw [avg_mul (hg 4 (by decide)) hv,avg_inv,hd 4 (by decide),hd 8 (by decide)]

theorem full_value : fullIntegral = Real.log 32 := by
  have h (N : ℕ) (hn : 2+1<N) :
      Good (fun x => coeff N 2 x 0) ∧
      avg (fun x => coeff N 2 x 0) = Real.log (N:ℝ) := by
    constructor
    · intro z hz
      refine ⟨?_,coeff_ne hn hz.le (by simp)⟩
      unfold coeff
      fun_prop
    · refine (avg_disk (f:=fun x => coeff N 2 x 0)
        (by intro z _;unfold coeff;fun_prop) (fun _ hx => coeff_ne hn hx (by simp))).trans ?_
      simp [coeff]
  obtain ⟨h4,e4⟩ := h 4 (by decide)
  obtain ⟨h8,e8⟩ := h 8 (by decide)
  refine (Real.circleAverage_congr_sphere (fun x hx => avg_slice (on_unit hx))).trans ?_
  rw [Real.circleAverage_fun_add h4.integrable h8.integrable]
  change avg (fun x => coeff 4 2 x 0) + avg (fun x => coeff 8 2 x 0) = _
  rw [e4,e8,← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

end Smyth
