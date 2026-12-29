import Smyth.Spectral.Group

/-!
All constants below can be chosen before the two integer matrices are given.
-/
noncomputable section
open Finset Smyth.Many
open scoped Classical
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι]
variable {p : Labels ι} {K N W n t : ℕ} {x : Vec ι}

def Controls (p : Labels ι) (K W : ℕ) : Prop :=
  2 ≤ W ∧ ∀ t < T K, ∀ σ, ∑ i, amount p t σ i ≤ W

lemma controls (p : Labels ι) (K : ℕ) : ∃ W, Controls p K W := by
  let a (t : ℕ) (σ : ι → Bool) := ∑ i, amount p t σ i
  refine ⟨2 + ∑ t ∈ range (T K), ∑ σ, a t σ, Nat.le_add_right _ _,?_⟩
  intro t ht σ
  have h₁ := single_le_sum (f:=a t) (fun _ _ => Nat.zero_le _) (mem_univ σ)
  have h₂ := single_le_sum (f:=fun u => ∑ e, a u e) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr ht)
  exact h₁.trans (h₂.trans (Nat.le_add_left _ _))

lemma smooth_bound (h : Controls p K W) (hN : 2*W ≤ N) (ht : t < T K) (σ : ι → Bool) :
    ∑ i, amount p t σ i < N ^ q K t := by
  have hq := (qpos K).trans_le (qge K t)
  have hw := h.1
  exact (h.2 t ht σ).trans_lt ((show W < N by omega).trans_le (Nat.le_self_pow hq.ne' _))

lemma code_bound (h : Controls p K W) (ht : t < T K) (x : Vec ι) :
    code p x ^ t ≤ W ^ len x := by
  obtain ⟨σ,f,hf⟩ := words_surject x
  have he : code p x = ∏ j, prime p (f j) (σ (f j)) := by
    exact (congrArg (code p) hf).symm.trans (signed_code _ _ _)
  rw [he,←prod_pow]
  have hb (i : ι) : amount p t σ i ≤ W :=
    (single_le_sum (f:=amount p t σ) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (h.2 t ht σ)
  have hm := Finset.prod_le_prod (s:=univ) (f:=fun j => amount p t σ (f j)) (g:=fun _ => W)
    (fun _ _ => Nat.zero_le _) (fun j _ => hb (f j))
  rw [prod_const,card_univ,Fintype.card_fin] at hm
  exact hm

def shortBase (ι : Type) [Fintype ι] (W : ℕ) := 2^Fintype.card ι * ((Fintype.card ι + 1)*W)^2

lemma short_bound (h : Controls p K W) (ht : t < T K) (hn : 0 < n) (hd : len x ≤ 2*n) :
    mult x * code p x ^ t ≤ shortBase ι W ^ n := by
  have hh : 1 ≤ (Fintype.card ι + 1) * W :=
    Nat.mul_pos (Nat.succ_pos _) (lt_of_lt_of_le (by decide) h.1)
  calc
    _ ≤ (2^Fintype.card ι * (Fintype.card ι+1)^len x) * W^len x :=
      Nat.mul_le_mul ((mult_bound _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_succ _) _))) (code_bound h ht _)
    _ = 2^Fintype.card ι * ((Fintype.card ι+1)*W)^len x := by rw [mul_pow,mul_assoc]
    _ ≤ _ := by
      unfold shortBase
      rw [mul_pow (2 ^ Fintype.card ι),←pow_mul ((Fintype.card ι+1)*W) 2 n]
      exact Nat.mul_le_mul (Nat.le_self_pow hn.ne' _) (Nat.pow_le_pow_right hh hd)

def shortCost (ι : Type) [Fintype ι] (K W : ℕ) := T K * K * shortBase ι W

lemma mass_bound {A : Columns κ ι} {B : Columns ρ ι}
    (h : Controls p K W) (hn : 0 < n) (hS : (Changes A B n).card ≤ K)
    (hd : Initial A B n) :
    ∑ t ∈ range (T K), ∑ i ∈ Changes A B n, |mass len (code p) (coeff A B) i t| ≤
      (shortCost ι K W:ℝ)^n := by
  let S := Changes A B n
  have hi (t) (ht : t ∈ range (T K)) (x) (hx : x ∈ S) :
      |mass len (code p) (coeff A B) x t| ≤ (shortBase ι W : ℝ)^n := by
    obtain ⟨h₁,h₂⟩ := mem_changes.mp hx
    have he : (1:ℝ) ≤ len x := by exact_mod_cast (hn.trans_le (hd _ h₂))
    unfold mass
    rw [abs_div,abs_mul,coeff_abs h₂,abs_of_nonneg (by positivity : (0:ℝ) ≤ (code p x:ℝ)^t),
      abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_trans (div_le_self (by positivity) he)
    exact_mod_cast short_bound h (mem_range.mp ht) hn h₁
  calc
    _ ≤ ∑ _t ∈ range (T K), ∑ _x ∈ S, (shortBase ι W:ℝ)^n :=
      sum_le_sum (fun t ht => sum_le_sum (hi t ht))
    _ = (T K:ℝ) * S.card * (shortBase ι W:ℝ)^n := by
      simp only [sum_const,card_range,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      unfold shortCost
      rw [Nat.cast_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Nat.mul_le_mul_left (T K) hS).trans (Nat.le_self_pow hn.ne' _))
        (by positivity)

end Smyth.Spec
