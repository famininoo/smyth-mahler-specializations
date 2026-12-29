import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Consecutive moments of a finite exponential sum. -/
noncomputable section
open Finset
namespace Smyth.Spec

lemma moments {α : Type} (S : Finset α) (x : α → ℝ)
    (hx : Set.InjOn x ↑S) (c : α → ℝ)
    (he : ∀ j ≤ S.card, ∑ i ∈ S, c i * x i ^ j = 0) :
    ∀ i ∈ S, c i = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert u S hu ih =>
    have hin : Set.InjOn x ↑S :=
      hx.mono (by exact_mod_cast subset_insert u S)
    have h (j : ℕ) (hj : j ≤ S.card) :
        ∑ i ∈ S, (c i * (x i - x u)) * x i ^ j = 0 := by
      have hj' : j+1 ≤ (insert u S).card := by rw [card_insert_of_notMem hu];omega
      have ha := he (j+1) hj'
      have hb := he j (by omega)
      rw [sum_insert hu] at ha hb
      calc
        _ = (∑ i ∈ S, c i * x i ^ (j+1)) - (∑ i ∈ S, c i * x i ^ j) * x u := by
          rw [sum_mul,←sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [pow_succ] at ha
          linear_combination ha - x u * hb
    have hh := ih hin _ h
    have hi (i) (h : i ∈ S) : c i = 0 := by
      apply (mul_eq_zero.mp (hh i h)).resolve_right
      intro heq
      have heq' := hx (mem_insert_of_mem h) (mem_insert_self u S) (sub_eq_zero.mp heq)
      exact hu (heq' ▸ h)
    have h₀ := he 0 (Nat.zero_le _)
    rw [sum_insert hu,sum_eq_zero (fun i h => by rw [hi i h,zero_mul]),pow_zero,mul_one,add_zero] at h₀
    intro i h'
    rcases mem_insert.mp h' with rfl|h'
    · exact h₀
    · exact hi _ h'

end Smyth.Spec
