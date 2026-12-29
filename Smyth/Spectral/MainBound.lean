import Smyth.Spectral.Error
import Smyth.Spectral.Product

/-! The principal product gives the sparse expression with a uniform tail. -/
noncomputable section
open Finset Smyth.Many
open scoped Classical
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
variable {p : Labels ι} {K N W n : ℕ}

def mainCost (ι : Type) [Fintype ι] (K W : ℕ) := (T K * 2^Fintype.card ι * 4) * W^2

theorem main_bound (h : Controls p K W) (hN : 2*W ≤ N) (hn : 0 < n)
    (A : Columns κ ι) (B : Columns ρ ι) :
    |matrixMeasure (poly p K N) A - matrixMeasure (poly p K N) B +
      total (Changes A B n) len (code p) (coeff A B) K N| *
      (N:ℝ)^(2 * Q K * n) ≤ (mainCost ι K W:ℝ)^n := by
  have hw := h.1
  have hn' : 0 < N := by omega
  have hl : 2*W ≤ N ^ Q K := hN.trans (Nat.le_self_pow (qpos K).ne' _)
  have he : (N:ℝ)^(2 * Q K * n) = (↑(N^Q K):ℝ)^(2*n) := by
    rw [Nat.cast_pow,←pow_mul]
    ring_nf
  rw [poly_measure h hN,poly_measure h hN,total,←sum_sub_distrib,←sum_add_distrib]
  have ha :
      (T K:ℝ) * ((↑(Fintype.card (ι → Bool)):ℝ) * (4 * (W:ℝ)^(2*n))) ≤
        (mainCost ι K W:ℝ)^n := by
    unfold mainCost
    rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_mul (T K * 2^Fintype.card ι * 4),
      mul_pow,Nat.cast_pow W,←pow_mul]
    have hpow : (↑(T K * 2^Fintype.card ι * 4):ℝ) ≤ (↑(T K * 2^Fintype.card ι * 4):ℝ)^n :=
      by exact_mod_cast Nat.le_self_pow hn.ne' (T K * 2^Fintype.card ι * 4)
    apply le_trans _ (mul_le_mul_of_nonneg_right hpow (by positivity))
    push_cast
    exact le_of_eq (by ring)
  rw [←card_range (T K)] at ha
  apply le_trans _ ha
  apply sum_abs_scale _ _ (by positivity)
  intro t ht
  rw [←combine A B p K N t n,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,
    ←card_univ (α:=ι → Bool),he]
  apply sum_abs_scale _ _ (by positivity)
  intro σ _
  apply diff_approx (columns A σ) (columns B σ)
    (smooth_bound h hN (mem_range.mp ht) σ) (pow_pos hn' _) hl _ (by omega) (by omega)
  apply div_le_div₀
  · positivity
  · exact_mod_cast (h.2 t (mem_range.mp ht) σ)
  · positivity
  · exact_mod_cast Nat.pow_le_pow_right hn' (qge K t)

end Smyth.Spec
