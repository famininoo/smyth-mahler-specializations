import Smyth.Charts.Linear
import Smyth.Charts.Height
import Mathlib.LinearAlgebra.Vandermonde

/-! A polynomial family of nonnegative integral frames. Every r-row
selection from a Hermite form works for all but at most r(k−r) parameters.
The determinant expansion below uses the distinct row pivots. -/
noncomputable section
open Smyth.Many Matrix Finset
namespace Smyth.Spec.Chart
variable {k r s : ℕ} {A : Mat (Fin s) k} {a : Fin s → Fin k}
  {e : Fin r → Fin s} {f : Fin r → Fin k}

def sweep (k r t : ℕ) : Frame k r :=
  fun j i => t^i.val * (i.val+1)^j.val

def vander (f : Fin r → Fin k) : Matrix (Fin r) (Fin r) ℤ :=
  vandermonde (fun i => ((f i).val:ℤ)+1)

lemma vander_ne : (vander f).det ≠ 0 ↔ Function.Injective f := by
  rw [vander,det_vandermonde_ne_zero_iff]
  constructor
  · intro h i j he
    apply h
    simp [he]
  · intro h i j he
    exact h (Fin.ext (by exact_mod_cast add_right_cancel he))

def term (A : Mat (Fin s) k) (e : Fin r → Fin s) (f : Fin r → Fin k) : ℤ :=
  (∏ i, A (f i) (e i)) * (vander f).det

lemma sweep_det (A : Mat (Fin s) k) (e : Fin r → Fin s) (t : ℕ) :
    (matrixOf A (sweep k r t) e).det =
      ∑ f : Fin r → Fin k, term A e f * (t:ℤ)^(height f) := by
  let g (i : Fin r) (l : Fin k) : Fin r → ℤ :=
    fun j => (A l (e i) * (t:ℤ)^l.val) * ((l.val:ℤ)+1)^j.val
  have he : matrixOf A (sweep k r t) e =
      Matrix.of (fun i => ∑ l, g i l) := by
    ext i j
    simp only [matrixOf,Matrix.of_apply,tested,imageVec_apply,Finset.sum_apply,g,sweep]
    apply sum_congr rfl
    intro l _
    push_cast
    ring
  let D := (detRowAlternating : (Fin r → ℤ) [⋀^Fin r]→ₗ[ℤ] ℤ).toMultilinearMap
  rw [he]
  change D (fun i => ∑ l, g i l) = _
  rw [D.map_sum g]
  apply sum_congr rfl
  intro f _
  have hx : D (fun i => g i (f i)) =
      (∏ i, A (f i) (e i) * (t:ℤ)^(f i).val) * (vander f).det :=
    det_mul_column (fun i => A (f i) (e i) * (t:ℤ)^(f i).val) (vander f)
  rw [hx,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,term,height]
  ring

lemma term_inj (h : term A e f ≠ 0) : Function.Injective f :=
  vander_ne.mp (right_ne_zero_of_mul h)

lemma term_lo (ha : Pivot A a) (h : term A e f ≠ 0) (i : Fin r) :
    a (e i) ≤ f i := by
  by_contra! hh
  exact (prod_ne_zero_iff.mp (left_ne_zero_of_mul h) i (mem_univ _))
    ((ha.2 (e i)).2 _ hh)

lemma term_height (ha : Pivot A a) (h : term A e f ≠ 0) :
    height (a ∘ e) ≤ height f := sum_le_sum (fun i _ => term_lo ha h i)

lemma term_strict (ha : Pivot A a) (h : term A e f ≠ 0) (hf : f ≠ a ∘ e) :
    height (a ∘ e) < height f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  have hl : a (e i) < f i := lt_of_le_of_ne (term_lo ha h i) hi.symm
  exact sum_lt_sum (fun u _ => term_lo ha h u) ⟨i,mem_univ _,hl⟩

open Polynomial

def cert (A : Mat (Fin s) k) (a : Fin s → Fin k) (e : Fin r → Fin s) : ℤ[X] :=
  ∑ f : Fin r → Fin k, C (term A e f) * X^(height f - height (a ∘ e))

lemma cert_identity (ha : Pivot A a) (e : Fin r → Fin s) (t : ℕ) :
    (matrixOf A (sweep k r t) e).det =
      (t:ℤ)^height (a ∘ e) * (cert A a e).eval (t:ℤ) := by
  rw [sweep_det,cert,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro f _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  by_cases hh : term A e f = 0
  · simp [hh]
  · rw [mul_left_comm,←pow_add,Nat.add_sub_of_le (term_height ha hh)]

lemma cert_ne (ha : Pivot A a) (he : Function.Injective e) :
    cert A a e ≠ 0 := by
  have hn : term A e (a ∘ e) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (ha.2 _).1.ne'))
      (vander_ne.mpr (ha.1.injective.comp he))
  have hc : (cert A a e).eval 0 = term A e (a ∘ e) := by
    rw [cert,eval_finsetSum,sum_eq_single (a ∘ e)]
    · simp
    · intro f _ hf
      by_cases hh : term A e f = 0
      · simp [hh]
      · have hgap := Nat.sub_pos_of_lt (term_strict ha hh hf)
        simp [zero_pow hgap.ne']
    · simp
  intro hz
  rw [hz,eval_zero] at hc
  exact hn hc.symm

lemma cert_degree (ha : Pivot A a) (he : Function.Injective e) :
    (cert A a e).natDegree ≤ r*(k-r) := by
  unfold cert
  apply natDegree_sum_le_of_forall_le
  intro f _
  by_cases hh : term A e f = 0
  · simp [hh]
  · rw [natDegree_C_mul hh,natDegree_X_pow]
    exact height_bound (term_inj hh) (ha.1.injective.comp he)

end Smyth.Spec.Chart
