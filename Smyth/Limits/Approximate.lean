import Smyth.Limits.Expansion
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Finite character tests for every continuous observable on the torus -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}

open UnitAddTorus

def mean (f : C(Torus k, ℂ)) (A : MatrixAt k r) := ∫ x, f (phases A x)

lemma integrable (f : C(Torus k, ℂ)) (A : MatrixAt k r) :
    Integrable (fun x => f (phases A x)) :=
  (f.continuous.comp (phases_cont A)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma complex_integral (v : V r) :
    (∫ x, wave v x) = if v = 0 then (1:ℂ) else 0 := by
  by_cases he : v = 0
  · subst v; simp
  obtain ⟨y,hy⟩ := wave_half he
  have hh := integral_add_right_eq_self (μ:=volume) (wave v) y
  simp_rw [wave_shift,hy,mul_neg_one,integral_neg] at hh
  rw [if_neg he]
  linear_combination -hh / 2

lemma eval_monomial (v : V k) (x : Torus k) : mFourier v x = wave v x := by
  have h (s : Finset (Fin k)) :
      (∏ i ∈ s, fourier (v i) (x i)) = root (∑ i ∈ s, v i • x i) := by
    induction s using Finset.induction_on with
    | empty => simp [root]
    | insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi,ih]
      simp [fourier_apply,root,AddCircle.toCircle_add]
  exact h univ

lemma mean_monomial (v : V k) (A : MatrixAt k r) :
    mean (mFourier v) A = if Hit A v then 1 else 0 := by
  unfold mean
  simp_rw [eval_monomial,wave_compose]
  rw [complex_integral]
  unfold Hit
  split_ifs <;> rfl

lemma mean_add (f g : C(Torus k, ℂ)) (A : MatrixAt k r) :
    mean (f+g) A = mean f A + mean g A :=
  integral_add (integrable f A) (integrable g A)

lemma mean_smul (c : ℂ) (f : C(Torus k, ℂ)) (A : MatrixAt k r) :
    mean (c • f) A = c • mean f A :=
  integral_smul c (fun x => f (phases A x))

def FiniteRead (f : C(Torus k, ℂ)) :=
  ∃ S : Finset (V k), ∀ {r s : ℕ} (A : MatrixAt k r) (B : MatrixAt k s),
    (∀ x ∈ S, Hit A x ↔ Hit B x) → mean f A = mean f B

lemma finitely_read {f : C(Torus k, ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) : FiniteRead f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨v,rfl⟩ := h
    refine ⟨{v},fun {_ _} A B h => ?_⟩
    rw [mean_monomial,mean_monomial,propext (h v (mem_singleton_self v))]
  | zero => exact ⟨∅,fun {_ _} _ _ _ => by simp [mean]⟩
  | add f g _ _ ih ig =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨T,hT⟩ := ig
    refine ⟨S ∪ T,fun {_ _} A B h => ?_⟩
    rw [mean_add,mean_add,hS A B (fun x hx => h x (mem_union_left _ hx)),
      hT A B (fun x hx => h x (mem_union_right _ hx))]
  | smul c f _ ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨S,fun {_ _} A B h => by rw [mean_smul,mean_smul,hS A B h]⟩

lemma close (f g : C(Torus k, ℂ)) (A : MatrixAt k r) :
    dist (mean f A) (mean g A) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,mean,mean,← integral_sub (integrable f A) (integrable g A)]
  have h : ∀ x, ‖f (phases A x) - g (phases A x)‖ ≤ ‖f - g‖ :=
    fun x => (f-g).norm_coe_le_norm (phases A x)
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const
    (μ:=volume) (f:=fun x => f (phases A x) - g (phases A x)) (Eventually.of_forall h)

theorem continuous_test (f : C(Torus k, ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (V k), ∀ {r s : ℕ} (A : MatrixAt k r) (B : MatrixAt k s),
      (∀ x ∈ S, Hit A x ↔ Hit B x) → dist (mean f A) (mean f B) < ε := by
  have h : f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d:=Fin k)))) : Set C(UnitAddTorus (Fin k), ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (mFourier (d:=Fin k)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp h (ε/2) (by positivity)
  obtain ⟨S,hS⟩ := finitely_read hg
  refine ⟨S,fun {_ _} A B hh => ?_⟩
  have h1 := (close f g A).trans_lt hd
  have h2 := (close f g B).trans_lt hd
  rw [hS A B hh] at h1
  rw [dist_comm] at h2
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end Smyth.Limits
