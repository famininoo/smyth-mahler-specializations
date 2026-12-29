import Smyth.Spectral.Cut
import Smyth.Spectral.Vander

/-!
The sparse Fourier expression cannot cancel against the tail. One block
of consecutive measurements survives exact truncations on both sides.
-/
noncomputable section
open Finset
namespace Smyth.Spec

variable {α : Type} {S : Finset α} {d w : α → ℕ} {a : α → ℤ}
variable {K n N J h t : ℕ}

instance frontDec (K n h d : ℕ) : Decidable (Front K n h d) := by unfold Front;infer_instance

lemma entry_cut (hn : 0 < n) (hd : ∀ i ∈ S, n ≤ d i) (hh : h ≤ K)
    (_hf : ∀ i ∈ S, Front K n h (d i) ∨ D K*n + (h+1)*n ≤ D K*d i)
    (ht : GoodTime S d K n t) (N : ℕ) (w : α → ℕ) (a : α → ℤ) :
    cut S d w a K N (hi K n t h) - cut S d w a K N (lo K n t) =
      ∑ i ∈ S, if Front K n h (d i) then entry d w a K N i t else 0 := by
  classical
  unfold cut
  rw [← sum_sub_distrib, sum_eq_single_of_mem t (mem_range.mpr ht.1)]
  · rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i hmem
    have he : (q K t * d i ≤ hi K n t h) ↔ Front K n h (d i) := by
      have hpos : 0 < b K t := by have := bpos K;unfold b;omega
      unfold hi q Front
      rw [mul_comm (D K) (b K t),mul_assoc,mul_assoc,mul_assoc,←mul_add]
      exact Nat.mul_le_mul_left_iff hpos
    have hne : ¬ q K t * d i ≤ lo K n t := by
      have := Nat.mul_le_mul_left (q K t) (hd i hmem)
      have := lo_add K n t
      omega
    simp only [he,hne,if_false,sub_zero]
  · intro s hs hne
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro i hmem
    have hsep := separation ht.1 hh (ht.2 i hmem s (mem_range.mp hs) hne)
    have hle := lo_le K n t h
    rcases hsep with hleft|hright
    · rw [if_pos hleft,if_pos (hleft.trans hle)]
    · rw [if_neg (by omega),if_neg (by omega)]

def base (d w : α → ℕ) (K N : ℕ) (i : α) : ℝ :=
  (w i : ℝ) / (N:ℝ)^(D K * d i)

lemma entry_power (d w : α → ℕ) (a : α → ℤ) (K N : ℕ) (i : α) (r t : ℕ) :
    entry d w a K N i (r+t) = entry d w a K N i r * base d w K N i ^ t := by
  have hq : q K (r+t) * d i = q K r * d i + D K * d i * t := by
    unfold q b
    ring
  unfold entry mass base
  rw [hq,pow_add,pow_add,pow_mul (N:ℝ) (D K*d i) t, div_pow]
  ring

theorem decode (hn : 0 < n) (hS : S.card ≤ K) (hd : ∀ i ∈ S, n ≤ d i)
    (hd' : ∀ i ∈ S, d i ≤ 2*n) (hN : ceiling K J < N)
    (hw : ∑ t ∈ range (T K), ∑ i ∈ S, |mass d w a i t| ≤ (J:ℝ)^n)
    (ht : |total S d w a K N| * (N:ℝ)^(2 * Q K * n) ≤ (J:ℝ)^n)
    (hx : Set.InjOn (base d w K N) ↑S)
    {i : α} (hi₀ : i ∈ S) (hd₀ : d i = n) (hw₀ : 0 < w i) : a i = 0 := by
  classical
  obtain ⟨h,hh,hf⟩ := cluster hS d n
  obtain ⟨r,hg⟩ := consecutive hS d hn
  let F := S.filter (fun i => Front K n h (d i))
  have hF : F.card ≤ K := (card_filter_le _ _).trans hS
  have h₁ : ∀ j ∈ S, 0 < d j := fun j hj => hn.trans_le (hd j hj)
  have h₂ (t) (hgood : GoodTime S d K n t) : ∑ j ∈ F, entry d w a K N j t = 0 := by
    have hb := hi_bound hgood.1 hh n
    have ha := lo_le K n t h
    have he (j) (hj : j ∈ S) (s) (hs : s < T K) :=
      exact_slot hgood.1 hh (hd j hj) (hf j hj) (hgood.2 j hj s hs)
    have hlo := cut_zero (E:=lo K n t) hn hS h₁ hd' hN
      (by intro j hj s hs; specialize he j hj s hs;omega) (by omega) hw ht
    have hhi := cut_zero (E:=hi K n t h) hn hS h₁ hd' hN
      (by intro j hj s hs; specialize he j hj s hs;omega) hb hw ht
    unfold F
    rw [sum_filter, ←entry_cut hn hd hh hf hgood,hlo,hhi,sub_zero]
  have hx' := hx.mono (show (↑F : Set α) ⊆ ↑S from fun _ hx => (mem_filter.mp hx).1)
  have he (j) (hj : j ≤ F.card) :
      ∑ u ∈ F, entry d w a K N u r * base d w K N u ^ j = 0 := by
    simp_rw [←entry_power]
    exact h₂ _ (hg j (hj.trans hF))
  have hi : i ∈ F := mem_filter.mpr ⟨hi₀, by unfold Front; rw [hd₀];omega⟩
  have hh₀ := moments _ _ hx' _ he _ hi
  have hp : 0 < N := by omega
  have hi' : 0 < d i := hn.trans_eq hd₀.symm
  unfold entry mass at hh₀
  by_contra hne
  exact (div_ne_zero (div_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr hne) (by positivity))
    (by positivity)) (by positivity)) hh₀

end Smyth.Spec
