import Smyth.Spectral.Window
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
A sparse rational sum with a gap can be cut exactly in the presence of a
small real error. There are at most K distinct indices, though the integer
multiplicities can be exponentially large.
-/
noncomputable section
open Finset
namespace Smyth.Spec

variable {α : Type} {S : Finset α} {d w : α → ℕ} {a : α → ℤ}
variable {K n N J E t : ℕ}

def mass (d w : α → ℕ) (a : α → ℤ) (i : α) (t : ℕ) : ℝ :=
  (a i : ℝ) * (w i : ℝ) ^ t / (d i : ℝ)

def entry (d w : α → ℕ) (a : α → ℤ) (K N : ℕ) (i : α) (t : ℕ) : ℝ :=
  mass d w a i t / (N : ℝ) ^ (q K t * d i)

def cut (S : Finset α) (d w : α → ℕ) (a : α → ℤ) (K N E : ℕ) : ℝ :=
  ∑ t ∈ range (T K), ∑ i ∈ S, if q K t * d i ≤ E then entry d w a K N i t else 0

def total (S : Finset α) (d w : α → ℕ) (a : α → ℤ) (K N : ℕ) : ℝ :=
  ∑ t ∈ range (T K), ∑ i ∈ S, entry d w a K N i t

def ceiling (K J : ℕ) := 2^K * (J+J)

lemma nat_two_pow (hn : 0 < n) : 2*n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    by_cases h : n = 0
    · subst n;decide
    · specialize ih (by omega)
      omega

lemma prod_den (hS : S.card ≤ K) (hn : 0 < n) (hh : ∀ i ∈ S, d i ≤ 2*n) :
    (∏ i ∈ S,(d i : ℝ)) ≤ ((2:ℝ)^K)^n := by
  calc
    _ ≤ ∏ _i ∈ S, (2:ℝ)^n := by
      exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        (fun i hi => by exact_mod_cast (hh i hi).trans (nat_two_pow hn))
    _ ≤ _ := by
      rw [prod_const,←pow_mul,←pow_mul,mul_comm K]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hS)

lemma integer_sum {β : Type} (s : Finset β) (f : β → ℝ)
    (h : ∀ i ∈ s, ∃ z : ℤ, (z : ℝ) = f i) : ∃ z : ℤ, (z : ℝ) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    obtain ⟨a,ha⟩ := h i (mem_insert_self i s)
    obtain ⟨b,hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨a+b,by rw [Int.cast_add,ha,hb,sum_insert hi]⟩

lemma cut_integer (hd : ∀ i ∈ S, 0 < d i) (hN : 0 < N) :
    ∃ z : ℤ, (z : ℝ) = (∏ i ∈ S,(d i : ℝ)) * (N:ℝ)^E * cut S d w a K N E := by
  classical
  unfold cut
  rw [Finset.mul_sum]
  apply integer_sum
  intro t _
  rw [Finset.mul_sum]
  apply integer_sum
  intro i hi
  split
  next he =>
    let v := ∏ j ∈ S.erase i, d j
    have hv : (∏ j ∈ S,(d j : ℝ)) = (d i : ℝ) * (v:ℝ) := by
      unfold v
      rw [Nat.cast_prod, mul_prod_erase _ (fun j => (d j:ℝ)) hi]
    refine ⟨(v:ℤ)*(N:ℤ)^(E-q K t*d i)*a i*(w i:ℤ)^t,?_⟩
    have hp : (d i:ℝ) ≠ 0 := by exact_mod_cast (hd i hi).ne'
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have he' : (N:ℝ)^E = (N:ℝ)^(E-q K t*d i)*(N:ℝ)^(q K t*d i) := by
      rw [←pow_add,Nat.sub_add_cancel he]
    rw [hv,he',entry,mass]
    push_cast
    field_simp
  next => exact ⟨0,by simp⟩

lemma rem_bound (hN : 0 < N)
    (hs : ∀ i ∈ S, ∀ t < T K, q K t * d i ≤ E ∨ E+n ≤ q K t * d i)
    (hw : ∑ t ∈ range (T K), ∑ i ∈ S, |mass d w a i t| ≤ (J:ℝ)^n) :
    |total S d w a K N - cut S d w a K N E| * (N:ℝ)^(E+n) ≤ (J:ℝ)^n := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold total cut
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) hw
  intro t ht
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  split
  · simp
  next he =>
    have hb := (hs i hi t (mem_range.mp ht)).resolve_left he
    rw [sub_zero,entry,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)^(q K t*d i))]
    calc
      _ ≤ |mass d w a i t| / (N:ℝ)^(q K t*d i) * (N:ℝ)^(q K t*d i) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hb) (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)

lemma cut_zero (hn : 0 < n) (hS : S.card ≤ K)
    (hd : ∀ i ∈ S, 0 < d i) (hd' : ∀ i ∈ S, d i ≤ 2*n)
    (hN : ceiling K J < N)
    (hs : ∀ i ∈ S, ∀ t < T K, q K t * d i ≤ E ∨ E+n ≤ q K t * d i)
    (he : E+n ≤ 2 * Q K * n)
    (hw : ∑ t ∈ range (T K), ∑ i ∈ S, |mass d w a i t| ≤ (J:ℝ)^n)
    (ht : |total S d w a K N| * (N:ℝ)^(2 * Q K * n) ≤ (J:ℝ)^n) :
    cut S d w a K N E = 0 := by
  have hn' : 0 < N := by omega
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn'
  have hh := rem_bound hn' hs hw
  let c := cut S d w a K N E
  let y := total S d w a K N
  let P := ∏ i ∈ S,(d i : ℝ)
  have hP : 0 < P := prod_pos (fun i hi => by exact_mod_cast hd i hi)
  have h₁ : |y| * (N:ℝ)^(E+n) ≤ (J:ℝ)^n :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp he) (abs_nonneg y)) ht
  have h₂ : |c| * (N:ℝ)^(E+n) ≤ ((J:ℝ)+J)^n := by
    calc
      _ ≤ (|y| + |y-c|) * (N:ℝ)^(E+n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [sub_sub_cancel] using abs_sub (y) (y-c)
      _ ≤ (J:ℝ)^n+(J:ℝ)^n := by rw [add_mul]; exact add_le_add h₁ hh
      _ ≤ _ := by
        rw [←two_mul,←two_mul,mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  obtain ⟨z,hz⟩ := cut_integer (a:=a) (w:=w) (K:=K) (E:=E) hd hn'
  have h₃ : |(z:ℝ)| * (N:ℝ)^n < (N:ℝ)^n := by
    calc
      _ = P * (|c| * (N:ℝ)^(E+n)) := by
        change (z:ℝ) = P * (N:ℝ)^E * c at hz
        rw [hz,abs_mul,abs_of_pos (by positivity : 0 < P*(N:ℝ)^E),pow_add]
        ring
      _ ≤ ((2:ℝ)^K)^n * ((J:ℝ)+J)^n :=
        mul_le_mul (prod_den hS hn hd') h₂ (by positivity) (by positivity)
      _ < _ := by
        rw [←mul_pow]
        unfold ceiling at hN
        exact pow_lt_pow_left₀ (by exact_mod_cast hN) (by positivity) hn.ne'
  have hz' : z = 0 := by
    have h₄ : |(z:ℝ)| < 1 := by
      exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using h₃) (by positivity : (0:ℝ) ≤ N^n)
    have h₅ : |z| < 1 := by exact_mod_cast h₄
    rw [abs_lt] at h₅
    omega
  rw [hz',Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hP.ne' (by positivity))

end Smyth.Spec
