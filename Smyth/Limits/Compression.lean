import Smyth.Limits.Lattices

/-! # Approximating a kernel by larger kernels of one smaller quotient rank -/
noncomputable section
open Smyth.Many Smyth.Spec Filter
open scoped Classical Topology
namespace Smyth.Limits

variable {k r s : ℕ}

namespace RelSpace

def compress (n N : ℕ) : V (n+2) →ₗ[ℤ] V (n+1) where
  toFun x i := x i.succ + (N:ℤ) * x 0
  map_add' x y := by funext i;simp;ring
  map_smul' z x := by funext i;simp;ring

lemma compress_onto (n N : ℕ) : Function.Surjective (compress n N) := by
  intro y
  refine ⟨Fin.cons 0 y,?_⟩
  funext i
  simp [compress]

lemma detects (n : ℕ) (z : V (n+2)) :
    ∀ᶠ N in atTop, compress n N z = 0 ↔ z = 0 := by
  by_cases hz : ∃ N, compress n N z = 0
  · obtain ⟨N,hN⟩ := hz
    filter_upwards [eventually_gt_atTop N] with M hm
    refine ⟨fun he => ?_,by rintro rfl;exact map_zero _⟩
    have e : ∀ i : Fin (n+1), z i.succ + (N:ℤ) * z 0 = 0 := fun i => congrFun hN i
    have e' : z (0:Fin (n+1)).succ + (M:ℤ) * z 0 = 0 := congrFun he 0
    have h0 : z 0 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hm.ne : (N:ℤ) ≠ M))
      rw [mul_zero,sub_mul]
      linear_combination (e 0) - e'
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    simpa [h0] using e j
  exact Eventually.of_forall (fun N => ⟨fun h => (hz ⟨N,h⟩).elim,
    fun he => by rw [he,map_zero]⟩)

theorem approximants (K : RelSpace k) (h : 2 ≤ K.dim) :
    ∃ f : ℕ → RelSpace k, (∀ n, K < f n ∧ (f n).dim + 1 = K.dim) ∧
      ∀ x : V k, ∀ᶠ n in atTop, x ∈ (f n).val ↔ x ∈ K.val := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' h
  have h0 : ∃ g : V k →ₗ[ℤ] V (d+2), Function.Surjective g ∧ ∀ x, g x = 0 ↔ x ∈ K.val := by
    rw [← hd]
    exact ⟨K.project,K.project_onto,K.project_zero⟩
  obtain ⟨g,hg,hz⟩ := h0
  let f : ℕ → RelSpace k := fun n => ofMatrix (matrix ((compress d n).comp g))
  have e (n : ℕ) (x) : x ∈ (f n).val ↔ compress d n (g x) = 0 := by
    change SHNF.act (matrix ((compress d n).comp g)) x = 0 ↔ _
    rw [act_matrix];rfl
  refine ⟨f,fun n => ?_,fun x => ?_⟩
  · have hdim : (f n).dim = d+1 := dim_surj _ ((compress_onto d n).comp hg)
    refine ⟨lt_of_le_of_ne ?_ ?_,by omega⟩
    · change K.val ≤ (f n).val
      intro x hx
      rw [e,(hz _).mpr hx,map_zero]
    · intro h
      have h' := congrArg dim h
      omega
  · filter_upwards [detects d (g x)] with n hn
    exact (e n x).trans (hn.trans (hz x))

end RelSpace
end Smyth.Limits
