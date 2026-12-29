import Smyth.Spectral.Taylor

/-! Uniform estimates for differences of finite Fourier expansions. -/
noncomputable section
open Finset Smyth.Many
namespace Smyth.Spec

variable {α κ ρ : Type}

lemma sum_abs_scale (S : Finset α) (f : α → ℝ) {u r : ℝ} (hu : 0 ≤ u)
    (h : ∀ i ∈ S, |f i| * u ≤ r) : |∑ i ∈ S, f i| * u ≤ S.card * r := by
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hu).trans ?_
  rw [sum_mul]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

lemma abs_two {x y : ℝ} {r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) : |x-y| ≤ r+r :=
  (abs_sub _ _).trans (add_le_add hx hy)

theorem diff_approx [Fintype α] [Fintype κ] [Fintype ρ]
    {a : α → ℕ} (u : α → Vec κ) (v : α → Vec ρ) {C : ℕ} (hc : ∑ i, a i < C)
    {W L e d : ℕ} (hL : 0 < L) (hW : 2*W ≤ L)
    (h : (∑ i, a i : ℕ)/(C:ℝ) ≤ (W:ℝ)/L) (he : 0 < e) (hd : d ≤ e) :
    |value a u C - value a v C +
      ((∑ m ∈ range e, active a u C m) - ∑ m ∈ range e, active a v C m)| *
          (L:ℝ)^d ≤ 4 * (W:ℝ)^d := by
  have hh : (W:ℝ)/L ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast hW
  have ha := abs_two (approximate u hc h hh he) (approximate v hc h hh he)
  have hpow := pow_le_pow_of_le_one (by positivity : (0:ℝ) ≤ (W:ℝ)/L)
    (hh.trans (by norm_num)) hd
  have heq : value a u C - value a v C +
      ((∑ m ∈ range e, active a u C m) - ∑ m ∈ range e, active a v C m) =
      (value a u C - Real.log C + ∑ m ∈ range e, active a u C m) -
      (value a v C - Real.log C + ∑ m ∈ range e, active a v C m) := by ring
  rw [heq]
  apply le_trans (mul_le_mul_of_nonneg_right ha (by positivity))
  have hh' : 2 * ((W:ℝ)/L)^e + 2 * ((W:ℝ)/L)^e ≤ 4 * ((W:ℝ)/L)^d := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right hh' (by positivity))
  rw [div_pow,mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Smyth.Spec
