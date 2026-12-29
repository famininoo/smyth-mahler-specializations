import Smyth.Spectral.Packing

/-! Fourier coefficients of Haar probability on any monomial image. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset Smyth.Many
open scoped Classical
namespace Smyth.Spec

variable {κ α : Type} [Fintype κ]
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

def wave (v : Vec κ) (x : κ → U) := root (linear v x)

@[simp] lemma wave_norm (v : Vec κ) (x : κ → U) : ‖wave v x‖ = 1 := root_norm _

@[simp] lemma wave_zero (x : κ → U) : wave 0 x = 1 := by simp [wave,linear,root]

@[fun_prop] lemma wave_cont (v : Vec κ) : Continuous (wave v) := by
  unfold wave linear
  fun_prop

lemma wave_add (v w : Vec κ) (x : κ → U) : wave (v+w) x = wave v x * wave w x := by
  simp [wave,linear,add_smul,sum_add_distrib,root,AddCircle.toCircle_add]

lemma wave_sum (s : Finset α) (f : α → Vec κ) (x : κ → U) :
    wave (∑ i ∈ s, f i) x = ∏ i ∈ s, wave (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj,prod_insert hj,wave_add,ih]

lemma wave_half {v : Vec κ} (h : v ≠ 0) : ∃ y, wave v y = -1 := by
  obtain ⟨i,hi⟩ := some_coord h
  obtain ⟨t,ht⟩ := divide hi (((1/2:ℝ)):U)
  refine ⟨Pi.single i t,?_⟩
  rw [wave,on_single,ht]
  simp only [root,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one]
  rw [show 2 * Real.pi * (1/2:ℝ) = Real.pi by ring,Complex.exp_pi_mul_I]

lemma wave_integral (v : Vec κ) :
    (∫ x, (wave v x).re) = if v = 0 then (1:ℝ) else 0 := by
  by_cases he : v = 0
  · subst v; simp
  obtain ⟨y,hy⟩ := wave_half he
  have eq (x : κ → U) : (wave v (x+y)).re = -(wave v x).re := by
    have h : wave v (x+y) = wave v x * wave v y := by
      simp [wave,linear_add,root,AddCircle.toCircle_add]
    rw [h,hy,mul_neg_one,Complex.neg_re]
  have hh := integral_add_right_eq_self (μ:=volume) (fun x => (wave v x).re) y
  simp_rw [eq,integral_neg] at hh
  rw [if_neg he]
  linarith

variable [Fintype α]

def signal (a : α → ℕ) (v : α → Vec κ) (x : κ → U) := ∑ i, (a i:ℂ) * wave (v i) x

@[fun_prop] lemma signal_cont (a : α → ℕ) (v : α → Vec κ) : Continuous (signal a v) := by
  unfold signal
  fun_prop

lemma signal_bound (a : α → ℕ) (v : α → Vec κ) (x : κ → U) :
    ‖signal a v x‖ ≤ (∑ i, a i : ℕ) := by
  unfold signal
  refine le_trans (norm_sum_le _ _) ?_
  simp

def active (a : α → ℕ) (v : α → Vec κ) (C d : ℕ) : ℝ :=
  ∑ f : Fin d → α, if (∑ j, v (f j)) = 0 then
    ((∏ j, a (f j) : ℕ) : ℝ)/d/(C:ℝ)^d else 0

lemma signal_power (a : α → ℕ) (v : α → Vec κ) (x : κ → U) (C d : ℕ) :
    ((signal a v x / C)^d / d).re =
      ∑ f : Fin d → α, ((∏ j, a (f j) : ℕ) : ℝ)/d/(C:ℝ)^d *
        (wave (∑ j, v (f j)) x).re := by
  rw [div_pow,signal,Fintype.sum_pow,sum_div,sum_div,Complex.re_sum]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib,wave_sum]
  push_cast
  have eq : ((∏ i, (a (f i):ℂ)) * ∏ i, wave (v (f i)) x) / (C:ℂ)^d / d =
      ↑((∏ i,(a (f i):ℝ)) / d / (C:ℝ)^d) * ∏ i, wave (v (f i)) x := by
    push_cast
    ring
  rw [eq,Complex.re_ofReal_mul]

lemma signal_integral (a : α → ℕ) (v : α → Vec κ) (C d : ℕ) :
    (∫ x, ((signal a v x / C)^d / d).re) = active a v C d := by
  simp_rw [signal_power]
  rw [integral_finsetSum]
  · unfold active
    apply sum_congr rfl
    intro f _
    rw [integral_const_mul,wave_integral]
    simp
  · intro f _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

end Smyth.Spec
