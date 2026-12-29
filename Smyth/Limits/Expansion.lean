import Smyth.Limits.Values
import Smyth.Limits.Concentration

/-! # Grouping colliding frequencies after an integral monomial substitution -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

def phases (A : MatrixAt k r) (t : Torus r) : Torus k := fun i => linear (A i) t

@[fun_prop] lemma phases_cont (A : MatrixAt k r) : Continuous (phases A) := by
  unfold phases linear
  fun_prop

lemma wave_compose (A : MatrixAt k r) (v : V k) (t : Torus r) :
    wave v (phases A t) = wave (imageVec A v) t := by
  have h : linear v (phases A t) = linear (imageVec A v) t := by
    simp only [linear,phases,imageVec_apply,smul_sum,sum_smul,mul_smul]
    exact sum_comm
  exact congrArg root h

def evaluate (P : Poly k) (x : Torus k) := atTorus P (fun i => root (x i))

def powers (d : Fin k →₀ ℕ) : V k := fun i => d i

lemma expand (P : Poly k) (x : Torus k) :
    evaluate P x = ∑ d ∈ P.support, ((P.coeff d:ℤ):ℂ) * wave (powers d) x := by
  rw [evaluate,atTorus,MvPolynomial.eval₂_eq']
  refine sum_congr rfl ?_
  intro d _
  have he : wave (powers d) x = ∏ i, root (x i) ^ d i := by
    change root (linear (powers d) x) = _
    have e (s : Finset (Fin k)) :
        root (∑ i ∈ s, (powers d) i • x i) = ∏ i ∈ s, root (x i) ^ d i := by
      induction s using Finset.induction_on with
      | empty => simp [root]
      | insert i s hi ih =>
        have h (a b : U) : root (a+b) = root a * root b := by
          simp [root,AddCircle.toCircle_add]
        rw [sum_insert hi,prod_insert hi,h,root_mul,ih]
        simp [powers]
    exact e univ
  rw [he,Int.coe_castRingHom]

@[fun_prop] lemma evaluate_cont (P : Poly k) : Continuous (evaluate P) := by
  simp_rw [show evaluate P = fun x =>
    ∑ d ∈ P.support, ((P.coeff d:ℤ):ℂ) * wave (powers d) x from funext (expand P)]
  fun_prop

def freq (A : MatrixAt k r) (d : Fin k →₀ ℕ) : V r := imageVec A (powers d)
def freqSet (P : Poly k) (A : MatrixAt k r) := P.support.image (freq A)
def grouped (P : Poly k) (A : MatrixAt k r) (v : V r) :=
  ∑ d ∈ P.support with freq A d = v, P.coeff d

def evaluateAt (P : Poly k) (A : MatrixAt k r) (x : Torus r) := evaluate P (phases A x)

@[fun_prop] lemma eval_cont (P : Poly k) (A : MatrixAt k r) : Continuous (evaluateAt P A) :=
  (evaluate_cont P).comp (phases_cont A)

theorem grouped_sum (P : Poly k) (A : MatrixAt k r) :
    evaluateAt P A = trig (freqSet P A) (fun v => (grouped P A v:ℂ)) := by
  funext x
  rw [evaluateAt,expand]
  simp_rw [wave_compose]
  have h : ∀ d ∈ P.support, freq A d ∈ freqSet P A :=
    fun d hd => mem_image_of_mem (freq A) hd
  rw [← sum_fiberwise_of_maps_to h (fun d => ((P.coeff d:ℤ):ℂ) * wave (imageVec A (powers d)) x)]
  unfold trig
  apply sum_congr rfl
  intro v _
  simp only [grouped,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [show imageVec A (powers d) = v from (mem_filter.mp hd).2]

def Proper (P : Poly k) (A : MatrixAt k r) : Prop := ∃ x, evaluateAt P A x ≠ 0

theorem uniform_small {P : Poly k} {A : MatrixAt k r} (ha : Proper P A)
    {N : ℕ} (hn : 0 < N) :
    volume.real (sublevel (evaluateAt P A) (radius P.support.card N)) ≤
      (P.support.card:ℝ) / N := by
  have h : ∃ v ∈ freqSet P A, grouped P A v ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := ha
    apply hx
    rw [grouped_sum,trig]
    exact sum_eq_zero fun i hi => by rw [h i hi,Int.cast_zero,zero_mul]
  obtain ⟨v,hv,hz⟩ := h
  have hv' : 1 ≤ ‖(grouped P A v:ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h : (1:ℤ) ≤ |grouped P A v| := by have := abs_pos.mpr hz;omega
    exact_mod_cast h
  rw [grouped_sum]
  exact small _ card_image_le hv hv' hn

end Smyth.Limits
