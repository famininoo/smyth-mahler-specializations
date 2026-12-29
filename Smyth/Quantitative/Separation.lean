import Smyth.Quantitative.Proportion

/-! An explicit lower and upper bound at the first differing length. -/
noncomputable section
open Smyth.Many Finset
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι] {A : Columns κ ι} {B : Columns ρ ι}
  {K J H N n W : ℕ} {p : Labels ι}

lemma abs_total (hn : Initial A B n) (hN : 0 < N) (p : Labels ι) (K : ℕ) :
    |total (Changes A B n) len (code p) (coeff A B) K N| * (N:ℝ)^(Q K*n) ≤
      ∑ t ∈ range (T K), ∑ x ∈ Changes A B n, |mass len (code p) (coeff A B) x t| := by
  unfold total
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro t _
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  unfold entry
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)^(q K t * len x))]
  have hle := Nat.mul_le_mul (qge K t) (hn x (mem_changes.mp hx).2)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hN : (1:ℝ) ≤ N) hle) (by positivity))
  exact (div_mul_cancel₀ _ (by positivity)).le

lemma plus_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 < n) :
    u^n+v^n ≤ (u+v)^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu (by linarith) _) hu)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (by linarith) _) hv)

def envelope (ι : Type) [Fintype ι] (K W : ℕ) :=
  mainCost ι K W + shortCost ι K W + 1

lemma separation_bounds [Fintype κ] [Fintype ρ]
    (h : Controls p K W) (hN : 2*W ≤ N) (hn : First A B n)
    (hd : (p none).val ∣ N) (hg : ceiling K (envelope ι K W) < N)
    (hS : (Changes A B n).card ≤ K) :
    let y := |matrixMeasure (poly p K N) A - matrixMeasure (poly p K N) B|
    1 < y * (N:ℝ)^(2*Q K*n) ∧ y * (N:ℝ)^(Q K*n) ≤ (envelope ι K W : ℝ)^n := by
  obtain ⟨⟨x,hx,hxn⟩,hi⟩ := hn
  have hn : 0 < n := by
    by_contra! h
    have hz := len_eq_zero.mp (show len x = 0 by omega)
    simp [Different,hz] at hx
  have ht : x ∈ Changes A B n := mem_changes.mpr ⟨by omega,hx⟩
  have hp : 0 < N := by omega
  let u := matrixMeasure (poly p K N) A - matrixMeasure (poly p K N) B
  let z := total (Changes A B n) len (code p) (coeff A B) K N
  let m := mainCost ι K W
  let a := shortCost ι K W
  have hb : |u+z| * (N:ℝ)^(2*Q K*n) ≤ (m:ℝ)^n := main_bound h hN hn A B
  have hw := mass_bound h hn hS hi
  have he : ∑ t ∈ range (T K), ∑ i ∈ Changes A B n, |mass len (code p) (coeff A B) i t| ≤
      (envelope ι K W:ℝ)^n := by
    refine hw.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    unfold envelope
    exact_mod_cast (by omega : a ≤ m + a + 1)
  constructor
  · change 1 < |u| * (N:ℝ)^(2*Q K*n)
    by_contra! hu
    have hz : |z| * (N:ℝ)^(2*Q K*n) ≤ (envelope ι K W:ℝ)^n := by
      have hl : |z| ≤ |u+z| + |u| := by simpa using abs_sub (u+z) u
      apply le_trans (mul_le_mul_of_nonneg_right hl (by positivity))
      rw [add_mul]
      apply le_trans (add_le_add hb hu)
      have h₁ : (m:ℝ)^n+1 ≤ (m+1:ℝ)^n := by
        simpa using plus_pow (u:=(m:ℝ)) (v:=1) (by positivity) (by positivity) hn
      refine h₁.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      unfold envelope
      exact_mod_cast (by omega : m+1 ≤ m+a+1)
    have hf := decode hn hS (fun _ h => hi _ (mem_changes.mp h).2)
      (fun _ h => (mem_changes.mp h).1) hg he hz
      (code_base_injective p hd hp _).injOn ht hxn (code_pos _ _)
    exact coeff_ne hx hf
  · change |u| * (N:ℝ)^(Q K*n) ≤ _
    have hu : |u| ≤ |u+z| + |z| := by simpa using abs_sub (u+z) z
    have h₁ := pow_le_pow_right₀ (by exact_mod_cast hp : (1:ℝ) ≤ N)
      (show Q K*n ≤ 2*Q K*n by nlinarith)
    have h₂ : |z| * (N:ℝ)^(Q K*n) ≤ (a:ℝ)^n := (abs_total hi hp p K).trans hw
    apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity))
    rw [add_mul]
    apply le_trans (add_le_add ((mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans hb) h₂)
    refine (plus_pow (by positivity) (by positivity) hn).trans
      (pow_le_pow_left₀ (by positivity) ?_ _)
    unfold envelope
    exact_mod_cast (Nat.le_succ (m+a))

end Smyth.Spec
