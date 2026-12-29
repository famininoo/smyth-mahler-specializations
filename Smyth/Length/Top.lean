import Smyth.Length.Height

/-! # The unique possible value at the uppermost nonempty layer -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def idMat (n : ℕ) := matrix (LinearMap.id : V n →ₗ[ℤ] V n)

lemma wave_id (x : Torus k) (i : Fin k) : wave (idMat k i) x = root (x i) := by
  simp [idMat,matrix,wave,linear,Pi.single_apply,ite_smul]

lemma sign_size {a : Fin (k+1) → ℤ} (ha : ∀ i, a i ≠ 0) (hw : weight a ≤ k+1)
    (i : Fin (k+1)) : a i = 1 ∨ a i = -1 := by
  have hlo (j) : 1 ≤ (a j).natAbs := Int.natAbs_pos.mpr (ha j)
  by_contra hn
  have h : ∑ _j : Fin (k+1), 1 < ∑ j, (a j).natAbs := by
    refine Finset.sum_lt_sum (fun j _ => hlo j) ⟨i,mem_univ _,?_⟩
    have := hlo i
    omega
  exact hw.not_gt (by simpa [weight] using h)

lemma sign_shift (a b : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    ∃ t : U, (a:ℂ)*root t = (b:ℂ) := by
  have he : root (((1/2:ℝ)):U) = -1 := by
    simp only [root,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one]
    rw [show 2 * Real.pi * (1/2:ℝ) = Real.pi by ring,Complex.exp_pi_mul_I]
  have h0 : root 0 = 1 := by simp [root]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨0,by simp [h0]⟩
  · exact ⟨((1/2:ℝ):U),by rw [he];simp⟩
  · exact ⟨((1/2:ℝ):U),by rw [he];simp⟩
  · exact ⟨0,by simp [h0]⟩

/-- Mahler measure of the sum of one and k independent variables. -/
def topValue (k : ℕ) := matrixMeasure (affine (fun _ : Fin (k+1) => 1)) (idMat k)

lemma signs {a : Fin (k+1) → ℤ} (ha : ∀ i, a i ≠ 0) (hw : weight a ≤ k+1) :
    matrixMeasure (affine a) (idMat k) = topValue k := by
  let P := affine (fun _ : Fin (k+1) => 1)
  choose y hy using fun j : Fin k =>
    sign_shift (a 0) (a j.succ) (sign_size ha hw 0) (sign_size ha hw _)
  have hn : ‖(a 0:ℂ)‖ = 1 := by rcases sign_size ha hw 0 with h|h <;> simp [h]
  have h (x) : evaluateAt (affine a) (idMat k) x =
      (a 0:ℂ)*evaluateAt P (idMat k) (x+y) := by
    unfold P
    simp only [affine_eval,Int.cast_one,one_mul,wave_shift,wave_id,mul_add,mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← hy,mul_right_comm,mul_assoc]
  let g := fun x => Real.log ‖evaluateAt P (idMat k) x‖
  change (∫ x, Real.log ‖evaluateAt (affine a) (idMat k) x‖) = ∫ x, g x
  rw [← integral_add_right_eq_self (μ:=volume) g y]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only [g];rw [h,norm_mul,hn,one_mul]

theorem uppermost (B : ℕ) (hB : 3 ≤ B) :
    derivedSet^[B-2] (budget B) ⊆ {topValue (B-1)} := by
  rw [show B-2=B-3+1 by omega]
  intro x hx
  obtain ⟨n,hn,a,hc,hd,hg⟩ := penultimate hx
  have e : n = B-1 := by omega
  obtain ⟨hw,ha⟩ := mem_codes.mp hc
  have hu : x ∈ values (affine a) n := by
    have h' : x ∈ values (affine a) (B-3+2) := genuine_subset _ _ hg
    rwa [show B-3+2=n by omega] at h'
  rw [(two_matrix (affine a)).top] at hu
  refine Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp hu).trans ?_)
  rw [← e]
  exact signs ha (by omega)

end Smyth.Length
