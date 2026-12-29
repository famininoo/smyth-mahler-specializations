import Smyth.Spectral.MainBound
import Smyth.Spectral.Secondary
import Smyth.Local.Auxiliary

/-!
Select one ordinary polynomial, uniform in the matrices and their row counts.
The auxiliary prime choice occurs after the principal product is fixed.
-/
noncomputable section
open Finset Smyth.Many MeasureTheory
open scoped Classical
namespace Smyth.Spec

def cost (ι : Type) [Fintype ι] (W : ℕ) :=
  mainCost ι (capacity ι) W + secondaryCost ι + shortCost ι (capacity ι) W

def scale (ι : Type) [Fintype ι] (N : ℕ) := N ^ (2*Q (capacity ι))

structure Data (ι : Type) [Fintype ι] where
  p : Labels ι
  W : ℕ
  N : ℕ
  h : Controls p (capacity ι) W
  dom : 2*W ≤ N
  large : ceiling (capacity ι) (cost ι W) < N
  dv : (p none).val ∣ N
  l : Test ι → Nat.Primes
  read : ∀ u v : ι → ℤ, rowMeasure (poly p (capacity ι) N * auxiliary (scale ι N) l) u =
      rowMeasure (poly p (capacity ι) N * auxiliary (scale ι N) l) v →
      ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ i, a * u i = b * v i

variable {ι κ ρ : Type} [Fintype ι]

lemma scale_ge (ι : Type) [Fintype ι] (N : ℕ) : N ≤ scale ι N :=
  Nat.le_self_pow (Nat.mul_pos (by decide) (qpos _)).ne' _

theorem exists_data (ι : Type) [Fintype ι] : Nonempty (Data ι) := by
  let p := labels ι
  let K := capacity ι
  obtain ⟨W,h⟩ := controls p K
  let R := ceiling K (cost ι W) + 2*W + 1
  let N := (p none).val * R
  have hle : R ≤ N := Nat.le_mul_of_pos_left _ (p none).property.pos
  have hN : 2*W ≤ N := by unfold R at hle;omega
  have h₄ : 4 ≤ scale ι N := le_trans (by have := h.1;omega) (scale_ge _ _)
  obtain ⟨l,hl⟩ := auxiliary_exists (show 3 ≤ scale ι N by omega)
    (U:=poly p K N) (fun _ hx => poly_ne h hN hx)
  exact ⟨p,W,N,h,hN,by change ceiling K _ < N;unfold R at hle;omega,
    dvd_mul_right _ _,l,hl⟩

namespace Data

variable (r : Data ι)

def P : MvPolynomial ι ℤ := poly r.p (capacity ι) r.N * auxiliary (scale ι r.N) r.l

lemma n_ge : 4 ≤ r.N := by have := r.h.1;have := r.dom;omega

lemma n_pos : 0 < r.N := lt_of_lt_of_le (by decide) r.n_ge

lemma scale_four : 4 ≤ scale ι r.N := r.n_ge.trans (scale_ge _ _)

lemma scale_three : 3 ≤ scale ι r.N := le_trans (by decide) r.scale_four

theorem torus (x : ι → ℂ) (hx : ∀ i, ‖x i‖ = 1) : atTorus r.P x ≠ 0 := by
  unfold P atTorus
  rw [MvPolynomial.eval₂_mul]
  exact mul_ne_zero (poly_ne r.h r.dom hx) (auxiliary_ne r.scale_three _ hx)

theorem full : Full r.P := by
  apply full_of_width
  intro i
  obtain ⟨Z,hZ⟩ := auxiliary_dvd r.l (scale ι r.N) i
  have hm : r.P = _ := (show r.P = _ from congrArg (poly r.p (capacity ι) r.N * ·) hZ)
  rw [mul_left_comm] at hm
  have hne : poly r.p (capacity ι) r.N * Z ≠ 0 := by
    intro hzero
    have h := r.torus (fun _ => 1) (fun _ => norm_one)
    rw [hm,hzero,mul_zero,atTorus,MvPolynomial.eval₂_zero] at h
    exact h rfl
  rw [hm]
  have hl := (r.l (i,i,false)).property.pos
  have hs : 0 < scale ι r.N := lt_of_lt_of_le (by decide) r.scale_three
  exact width_factor _ hne _ (by positivity) (by positivity)

variable [Fintype κ] [Fintype ρ]
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

lemma measure (A : Columns κ ι) :
    matrixMeasure r.P A = matrixMeasure (poly r.p (capacity ι) r.N) A +
      matrixMeasure (auxiliary (scale ι r.N) r.l) A := by
  let M := poly r.p (capacity ι) r.N
  let V := auxiliary (scale ι r.N) r.l
  have h₁ (x : κ → U) : atTorus M (output A x) ≠ 0 :=
    poly_ne r.h r.dom (fun _ => root_norm _)
  have h₂ (x : κ → U) : atTorus V (output A x) ≠ 0 :=
    auxiliary_ne r.scale_three _ (fun _ => root_norm _)
  have he (x : κ → U) : Real.log ‖atTorus r.P (output A x)‖ =
      Real.log ‖atTorus M (output A x)‖ + Real.log ‖atTorus V (output A x)‖ := by
    have hp : atTorus r.P (output A x) = atTorus M (output A x) * atTorus V (output A x) :=
      MvPolynomial.eval₂_mul _ _
    rw [hp,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (h₁ x)) (norm_ne_zero_iff.mpr (h₂ x))]
  unfold matrixMeasure
  simp_rw [he]
  apply integral_add
  · unfold M
    simp_rw [log_poly r.h r.dom]
    exact integrable_finsetSum _ (fun t ht => integrable_finsetSum _
      (fun σ _ => sample_integrable _ (smooth_bound r.h r.dom (mem_range.mp ht) σ)))
  · unfold V
    simp_rw [log_auxiliary r.scale_three]
    exact integrable_finsetSum _ (fun t _ => sample_integrable _ (pair_gap r.scale_three (r.l t)))

private lemma upper_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : 0 < n) :
    x^n + y^n ≤ (x+y)^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) _) hx)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (by linarith) _) hy)

theorem error {A : Columns κ ι} {B : Columns ρ ι} {n : ℕ}
    (hn : 0 < n) (hi : Initial A B n) :
    |matrixMeasure r.P A - matrixMeasure r.P B +
        total (Changes A B n) len (code r.p) (coeff A B) (capacity ι) r.N| *
      (r.N:ℝ)^(2 * Q (capacity ι) * n) ≤ (cost ι r.W:ℝ)^n := by
  have hm := main_bound r.h r.dom hn A B
  have ha := aux_bound r.scale_four r.l hn hi
  unfold scale at ha
  rw [Nat.cast_pow,←pow_mul] at ha
  rw [r.measure,r.measure,add_sub_add_comm,add_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
  rw [add_mul]
  refine (add_le_add hm ha).trans ?_
  refine le_trans (upper_pow (by positivity) (by positivity) hn) ?_
  unfold cost
  rw [Nat.cast_add,Nat.cast_add]
  exact pow_le_pow_left₀ (by positivity) (by simp) _

end Data
end Smyth.Spec
