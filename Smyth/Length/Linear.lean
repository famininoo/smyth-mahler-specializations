import Smyth.Limits.Question

/-!
# A sparse polynomial whose highest accumulation point is log k

At the borderline coefficient k we must allow zeros of the polynomial
k − X₁ − ⋯ − Xₖ. The small-value estimate controls these zero sets.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def form (k : ℕ) : Poly k := MvPolynomial.C (k:ℤ) - ∑ i : Fin k, MvPolynomial.X i

def walk (A : MatrixAt k r) (x : Torus r) := signal (fun _ => 1) A x

lemma evaluate_form (A : MatrixAt k r) (x : Torus r) :
    evaluateAt (form k) A x = (k:ℂ) - walk A x := by
  let e := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (output A x)
  change e (MvPolynomial.C (k:ℤ) - ∑ i : Fin k, MvPolynomial.X i) = _
  rw [map_sub,_root_.map_sum]
  simp [e,walk,Spec.signal,output,wave]

theorem bounded (A : MatrixAt k r) (x : Torus r) : ‖walk A x‖ ≤ k := by
  simpa [walk] using signal_bound (fun _ => 1) A x

@[fun_prop] theorem walk_cont (A : MatrixAt k r) : Continuous (walk A) :=
  signal_cont _ _

lemma proper (A : MatrixAt k r) (h : ∃ i, A i ≠ 0) : Proper (form k) A := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨x,hx⟩ := wave_half hi
  refine ⟨x,?_⟩
  rw [evaluate_form,sub_ne_zero]
  have hsum : ∑ j, (wave (A j) x).re < ∑ _j : Fin k, (1:ℝ) := by
    refine sum_lt_sum (fun j _ => (Complex.re_le_norm _).trans (wave_norm _ _).le)
      ⟨i,mem_univ _,?_⟩
    simp [hx]
  intro he
  have e := congrArg Complex.re he
  simp only [walk,Spec.signal,Nat.cast_one,one_mul,Complex.re_sum,Complex.natCast_re] at e
  simp [← e] at hsum

lemma proper_chart (K : RelSpace k) (h : 0 < K.dim) : Proper (form k) K.chart := by
  apply proper
  by_contra! ha
  let i : Fin K.dim := ⟨0,h⟩
  obtain ⟨x,hx⟩ := K.project_onto (Pi.single i 1)
  have hzero : SHNF.act K.chart x = 0 := by
    change (∑ j, x j • K.chart j) = 0
    simp [ha]
  rw [chart,act_matrix,hx] at hzero
  simpa using congrFun hzero i

theorem zero_null {P : Poly k} {A : MatrixAt k r} (h : Proper P A) :
    ∀ᵐ x, evaluateAt P A x ≠ 0 := by
  let E := {x | evaluateAt P A x = 0}
  have hz : volume.real E = 0 := by
    by_contra hn
    have h0 : 0 < volume.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨N,hN⟩ := exists_nat_gt ((P.support.card:ℝ)/volume.real E)
    have hv : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
    have he : (P.support.card:ℝ)/N < volume.real E := by
      rw [div_lt_iff₀ h0] at hN
      rw [div_lt_iff₀ hv,mul_comm]
      exact hN
    have hsub : E ⊆ sublevel (evaluateAt P A) (radius P.support.card N) := by
      intro x hx
      change ‖evaluateAt P A x‖ < _
      rw [show evaluateAt P A x = 0 from hx,norm_zero]
      unfold radius
      positivity
    exact he.not_ge ((measureReal_mono hsub).trans (uniform_small h (by exact_mod_cast hv)))
  rw [ae_iff]
  simpa [E] using ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz : volume E = 0)

end Smyth.Length
