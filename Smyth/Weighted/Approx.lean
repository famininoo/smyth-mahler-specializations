import Smyth.Weighted.Degree

/-! Fourier truncation at a common weighted length. -/
noncomputable section
open Finset Smyth.Many
open scoped Classical
namespace Smyth.Spec
variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
variable {p : Labels ι} {K N W m n : ℕ}

lemma shortened (A : Columns κ ι) (B : Columns ρ ι)
    (p : Labels ι) (K N t n : ℕ) (hm : 0 < m) :
    (∑ σ, ∑ d ∈ range (2*n/m+1), active (amount p t σ) (columns A σ) ((N^m) ^ q K t) d) -
    (∑ σ, ∑ d ∈ range (2*n/m+1), active (amount p t σ) (columns B σ) ((N^m) ^ q K t) d) =
    ∑ x ∈ trim A B m n, entry (stretch m) (code p) (numer A B m) K N x t := by
  rw [sum_comm,sum_comm (s:=univ) (t:=range (2*n/m+1)),←sum_sub_distrib]
  simp_rw [scale_entry hm]
  have he : trim A B m n = (Changes A B n).filter (fun x => len x ∈ range (2*n/m+1)) := by
    unfold trim
    apply filter_congr
    intro x _
    rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hm,mul_comm]
  rw [he,←sum_fiberwise_eq_sum_filter _ _ len (fun x =>
    entry len (code p) (coeff A B) K (N^m) x t)]
  apply sum_congr rfl
  intro d hd
  exact active_difference A B p K (N^m) t ((Nat.le_of_lt_succ (mem_range.mp hd)).trans
    (Nat.div_le_self _ _))

def scaledCost (ι : Type) [Fintype ι] (K W : ℕ) := (T K * 2^Fintype.card ι * 4) * W^3

lemma one_scaled (h : Controls p K W) (hN : 2*W ≤ N) (hm : 0 < m) (hn : 0 < n)
    (A : Columns κ ι) (B : Columns ρ ι) (t : ℕ) (ht : t < T K) (σ : ι → Bool) :
    let a := amount p t σ
    let C := (N^m) ^ q K t
    let e := 2*n/m+1
    |value a (columns A σ) C - value a (columns B σ) C +
      ((∑ d ∈ range e, active a (columns A σ) C d) -
       (∑ d ∈ range e, active a (columns B σ) C d))| *
        (N:ℝ)^(2*Q K*n) ≤ 4 * (W:ℝ)^(3*n) := by
  let e := 2*n/m+1
  have hw := h.1
  have hn' : 0 < N := by omega
  have hNm := hN.trans (Nat.le_self_pow hm.ne' _)
  have hl := hNm.trans (Nat.le_self_pow (qpos K).ne' _)
  have hab : (∑ i, amount p t σ i : ℕ) / (↑((N^m)^q K t):ℝ) ≤
      (W:ℝ)/(↑((N^m)^Q K):ℝ) := by
    apply div_le_div₀
    · positivity
    · exact_mod_cast (h.2 t ht σ)
    · positivity
    · exact_mod_cast Nat.pow_le_pow_right (pow_pos hn' m) (qge K t)
  have hh := diff_approx (columns A σ) (columns B σ)
    (smooth_bound h hNm ht σ) (pow_pos (pow_pos hn' _) _) hl hab
    (show 0 < e from Nat.succ_pos _) (le_refl e)
  have he₁ : 2*n ≤ m*e := by
    have he : 2*n/m < e := by unfold e;omega
    rw [Nat.div_lt_iff_lt_mul hm] at he
    rw [mul_comm m e]
    exact he.le
  have he₂ : e ≤ 3*n := by unfold e;have := Nat.div_le_self (2*n) m;omega
  have hpow : (N:ℝ)^(2*Q K*n) ≤ (↑((N^m)^Q K):ℝ)^e := by
    rw [Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul]
    apply pow_le_pow_right₀ (by exact_mod_cast hn')
    nlinarith only [Nat.mul_le_mul_left (Q K) he₁]
  exact le_trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
    (hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ W by omega)) he₂) (by norm_num)))

theorem scaled_bound (h : Controls p K W) (hN : 2*W ≤ N) (hm : 0 < m) (hn : 0 < n)
    (A : Columns κ ι) (B : Columns ρ ι) :
    |matrixMeasure (poly p K (N^m)) A - matrixMeasure (poly p K (N^m)) B +
      total (trim A B m n) (stretch m) (code p) (numer A B m) K N| *
      (N:ℝ)^(2 * Q K * n) ≤ (scaledCost ι K W:ℝ)^n := by
  have hNm := hN.trans (Nat.le_self_pow hm.ne' _)
  rw [poly_measure h hNm,poly_measure h hNm,total,←sum_sub_distrib,←sum_add_distrib]
  have ha :
      (T K:ℝ) * ((↑(Fintype.card (ι → Bool)):ℝ) * (4 * (W:ℝ)^(3*n))) ≤
        (scaledCost ι K W:ℝ)^n := by
    unfold scaledCost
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
  rw [←shortened A B p K N t n hm,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,
    ←card_univ (α:=ι → Bool)]
  apply sum_abs_scale _ _ (by positivity)
  exact fun σ _ => one_scaled h hN hm hn A B t (mem_range.mp ht) σ

end Smyth.Spec
