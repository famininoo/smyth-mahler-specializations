import Smyth.Winding

/-! # Exact root count of the specialized trinomial. -/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth


variable {a b N p : ℕ}

def tri (R : Type) [CommRing R] (N p a b : ℕ) : R[X] :=
  X^(a+b) - (C (N:R) * X^b - C (p:R))

lemma small_degree {R : Type} [CommRing R] [Nontrivial R] (N p b : ℕ) (ha : 0 < a) :
    (C (N:R) * X^b - C (p:R)).degree < ↑(a+b) := by
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le b (N:R))
      (WithBot.coe_lt_coe.mpr (by omega : b < a+b))
  · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by omega : 0 < a+b))

lemma tri_monic (R : Type) [CommRing R] [Nontrivial R] (N p b : ℕ) (ha : 0 < a) :
    (tri R N p a b).Monic :=
  monic_X_pow_sub (small_degree N p b ha)

lemma tri_degree (N p b : ℕ) (ha : 0 < a) :
    (tri ℂ N p a b).natDegree = a+b := by
  apply natDegree_eq_of_degree_eq_some
  rw [tri,degree_sub_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact small_degree N p b ha

lemma tri_eval (N p a b : ℕ) (z : ℂ) :
    (tri ℂ N p a b).eval z = z^(a+b) - ((N:ℂ) * z^b - (p:ℂ)) := by simp [tri]

lemma tri_constant (N p a : ℕ) (hb : 0 < b) :
    (tri ℂ N p a b).coeff 0 = (p:ℂ) := by
  rw [coeff_zero_eq_eval_zero,tri_eval,zero_pow hb.ne',
    zero_pow (by omega : a+b ≠ 0)]
  ring

lemma tri_map (N p a b : ℕ) :
    (tri ℤ N p a b).map (algebraMap ℤ ℂ) = tri ℂ N p a b := by
  simp [tri]

lemma tri_winds (a b : ℕ) (hN : p + 1 < N) :
    Winds (fun z => (tri ℂ N p a b).eval z) b := by
  have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let w (z : ℂ) := -(z^(a+b) + (p:ℂ)) / ((N:ℂ) * z^b)
  have hc : Continuous (fun t => w (loop t)) := by
    unfold w
    exact ((loop_cont.pow _).add continuous_const).neg.div
      (continuous_const.mul (loop_cont.pow _)) (fun t =>
        mul_ne_zero hN0 (pow_ne_zero _ (loop_ne t)))
  have hw (z : ℂ) (hz : ‖z‖ = 1) : ‖w z‖ < 1 := by
    unfold w
    rw [norm_div,norm_neg,norm_mul,norm_pow,hz,one_pow,mul_one,norm_natCast]
    have h : (p:ℝ)+1 < N := by exact_mod_cast hN
    rw [div_lt_one (by linarith [(Nat.cast_nonneg (α:=ℝ) p)])]
    exact lt_of_le_of_lt (norm_add_le _ _) (by rw [norm_pow,hz,one_pow,norm_natCast]; linarith)
  apply ((wind_power b).mul ((wind_const (neg_ne_zero.mpr hN0)).mul (wind_small w hc hw))).on_circle
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero : ‖z‖ ≠ 0)
  dsimp only [w]
  rw [tri_eval]
  field_simp
  ring

lemma no_circle (a b : ℕ) (hN : p+1 < N) (z : ℂ) (hz : z ∈ (tri ℂ N p a b).roots) :
    ‖z‖ ≠ 1 := by
  intro h
  exact (tri_winds a b hN).no_zero h (isRoot_of_mem_roots hz)

theorem tri_count (ha : 0 < a) (b : ℕ) (hN : p+1 < N) :
    inside (tri ℂ N p a b).roots = b :=
  count_inside _ (tri_monic _ _ _ _ ha) (tri_winds a b hN) (no_circle a b hN)

end Smyth
