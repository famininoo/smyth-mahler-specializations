import Smyth.Means
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Comparing averages on images of tori via translation invariance
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

abbrev U := UnitAddCircle
abbrev Plane := U × U

local instance prob : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩


def root (t : U) : ℂ := (AddCircle.toCircle t : ℂ)

@[simp] lemma root_norm (t : U) : ‖root t‖ = 1 := Circle.norm_coe _

@[fun_prop] lemma root_cont : Continuous root :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle)

lemma root_mul (u : U) (a : ℤ) : root (a • u) = (root u)^a := by
  rw [root,AddCircle.toCircle_zsmul,Circle.coe_zpow]; rfl

lemma divide {n : ℤ} (h : n ≠ 0) (x : U) : ∃ y : U, n • y = x := by
  induction x using QuotientAddGroup.induction_on
  rename_i a
  refine ⟨((a / (n:ℝ) : ℝ):U),?_⟩
  change n • ((a / (n:ℝ) : ℝ):U) = (a:U)
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr h)]

lemma one_avg (f : ℂ → ℂ) :
    (∫ t : U, Real.log ‖f (root t)‖) = avg f := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0]
  let g (θ : ℝ) := Real.log ‖f (circleMap 0 1 θ)‖
  have e (t : ℝ) : Real.log ‖f (root t)‖ = g (2 * Real.pi * t) := by
    simp [root,AddCircle.toCircle_apply_mk,Circle.coe_exp,g,circleMap]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_left g (by positivity),zero_add,mul_one,mul_zero]
  rfl

section
variable {G H : Type}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasureSpace G] [BorelSpace G] [CompactSpace G]
    [IsAddHaarMeasure (volume : Measure G)] [IsProbabilityMeasure (volume : Measure G)]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [MeasureSpace H] [BorelSpace H] [CompactSpace H] [SecondCountableTopology H]
    [IsAddHaarMeasure (volume : Measure H)] [IsProbabilityMeasure (volume : Measure H)]

theorem same_image (f : G → Plane) (g : H → Plane)
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ x y, f (x+y) = f x + f y) (hg' : ∀ x y, g (x+y) = g x + g y)
    (h : Set.range f = Set.range g) {L : Plane → ℝ} (hL : Continuous L) :
    (∫ x, L (f x)) = ∫ y, L (g y) := by
  let P (x : G) (y : H) := L (f x + g y)
  have hP : Continuous (Function.uncurry P) :=
    hL.comp ((hf.comp continuous_fst).add (hg.comp continuous_snd))
  have hi : Integrable (Function.uncurry P) ((volume : Measure G).prod (volume : Measure H)) :=
    hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e₁ (y) : (∫ x, P x y) = ∫ x, L (f x) := by
    obtain ⟨a,ha⟩ : g y ∈ Set.range f := h.symm ▸ Set.mem_range_self y
    simp only [P,←ha,← hf']
    exact integral_add_right_eq_self (fun x => L (f x)) a
  have e₂ (x) : (∫ y, P x y) = ∫ y, L (g y) := by
    obtain ⟨a,ha⟩ : f x ∈ Set.range g := h ▸ Set.mem_range_self x
    simp only [P,←ha,← hg']
    exact integral_add_left_eq_self (fun y => L (g y)) a
  have eq := integral_integral_swap (f:=P) hi
  simp_rw [e₁,e₂] at eq
  simpa using eq.symm

end

end Smyth.Many
