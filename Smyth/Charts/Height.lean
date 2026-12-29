import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Total exponents in the determinant expansion for a family of frames. -/
open Finset
namespace Smyth.Spec.Chart
variable {k r : ℕ} {f a : Fin r → Fin k}

def height (f : Fin r → Fin k) := ∑ i, (f i).val
def below (f : Fin r → Fin k) (i : Fin r) := (univ.filter (fun j => f j < f i)).card

lemma near_index (h : Function.Injective f) (i : Fin r) :
    below f i ≤ (f i).val ∧ (f i).val ≤ below f i + (k-r) := by
  let D := (univ.filter (fun j => f j < f i)).image f
  let E := univ.image f
  have hd : D.card = below f i := card_image_of_injective _ h
  have he : Eᶜ.card = k-r := by rw [card_compl];simp [E,card_image_of_injective _ h]
  have hl : D ⊆ Iio (f i) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_Iio.mpr (mem_filter.mp hj).2
  have hr : Iio (f i) ⊆ D ∪ Eᶜ := by
    intro y hy
    by_cases hz : y ∈ E
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,mem_Iio.mp hy⟩,rfl⟩)
    · exact mem_union_right _ (mem_compl.mpr hz)
  rw [←hd,←he,←Fin.card_Iio (f i)]
  exact ⟨card_le_card hl,(card_le_card hr).trans (card_union_le _ _)⟩

lemma twice_below (h : Function.Injective f) :
    2 * ∑ i, below f i = r*(r-1) := by
  have hb (i) : below f i = ∑ j, if f j < f i then 1 else 0 := by simp [below]
  simp_rw [hb]
  rw [two_mul]
  conv => lhs;rhs;rw [sum_comm]
  rw [←sum_add_distrib]
  have he (i j : Fin r) :
      (if f j < f i then (1:ℕ) else 0) + (if f i < f j then 1 else 0) =
        if j ≠ i then 1 else 0 := by
    by_cases hz : j = i
    · simp [hz]
    rcases lt_or_gt_of_ne (h.ne hz) with ht|ht
    · simp [hz,ht,ht.not_gt]
    · simp [hz,ht,ht.not_gt]
  simp_rw [←sum_add_distrib,he]
  have hc (i : Fin r) : ∑ j, (if j ≠ i then (1:ℕ) else 0) = r-1 := by
    rw [←sum_filter]
    simp [filter_ne',card_erase_of_mem]
  simp_rw [hc]
  simp

lemma height_bound (hf : Function.Injective f) (ha : Function.Injective a) :
    height f - height a ≤ r*(k-r) := by
  have he : (∑ i, below f i) = ∑ i, below a i := by
    have := twice_below hf
    have := twice_below ha
    omega
  have h₁ := sum_le_sum (s:=univ) (fun i _ => (near_index hf i).2)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => (near_index ha i).1)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he] at h₁
  unfold height
  rw [Nat.cast_id] at h₁
  omega

end Smyth.Spec.Chart
