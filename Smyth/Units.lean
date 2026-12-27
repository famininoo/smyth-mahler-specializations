import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Positive rational algebraic units and algebraic units from norms
-/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth

open scoped ComplexConjugate

def IntegralPair (z : ℂ) : Prop := IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹

namespace IntegralPair

variable {x y : ℂ}

theorem one : IntegralPair 1 := ⟨isIntegral_one, by rw [inv_one]; exact isIntegral_one⟩

theorem mul (hx : IntegralPair x) (hy : IntegralPair y) : IntegralPair (x*y) :=
  ⟨hx.1.mul hy.1,by rw [mul_inv_rev]; exact hy.2.mul hx.2⟩

theorem div (hx : IntegralPair x) (hy : IntegralPair y) : IntegralPair (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul ⟨hy.2,by rw [inv_inv];exact hy.1⟩

theorem pow (hx : IntegralPair x) (n : ℕ) : IntegralPair (x^n) :=
  ⟨hx.1.pow _,by rw [← inv_pow]; exact hx.2.pow _⟩

lemma norm_int (h : IsIntegral ℤ x) : IsIntegral ℤ (‖x‖:ℂ) := by
  apply IsIntegral.of_pow (show 0 < 2 by decide)
  rw [← ofReal_pow,Complex.sq_norm,← Complex.mul_conj]
  exact h.mul (h.map (starRingEnd ℂ).toIntAlgHom)

lemma norm (hx : IntegralPair x) : IntegralPair (‖x‖:ℂ) := by
  refine ⟨norm_int hx.1,?_⟩
  rw [← ofReal_inv, ← norm_inv]
  exact norm_int hx.2

lemma positive_rat_int {x : ℚ} (hx : 0 < x) (h : IsIntegral ℤ (x:ℂ)) : 1 ≤ x := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hh : IsIntegral ℤ x := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp h
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  change (k:ℚ) = x at hk
  rw [← hk] at hx ⊢
  norm_cast at hx ⊢

lemma positive_rat {x : ℚ} (hx : 0 < x) (h : IntegralPair (x:ℂ)) : x = 1 := by
  have hi : IsIntegral ℤ (↑(x⁻¹):ℂ) := by rw [Rat.cast_inv]; exact h.2
  exact le_antisymm ((one_le_inv₀ hx).mp (positive_rat_int (inv_pos.mpr hx) hi))
    (positive_rat_int hx h.1)

lemma quotient_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : IntegralPair ((m:ℂ)/(n:ℂ))) : m = n := by
  have ht : IntegralPair (↑((m:ℚ)/(n:ℚ)):ℂ) := by push_cast; exact h
  have he := positive_rat (by positivity : 0 < (m:ℚ)/(n:ℚ)) ht
  exact_mod_cast (div_eq_one_iff_eq (by positivity : (n:ℚ) ≠ 0)).mp he

lemma integral_prod {s : Multiset ℂ} (h : ∀ z ∈ s, IsIntegral ℤ z) :
    IsIntegral ℤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero];exact isIntegral_one
  | cons x s ih =>
    rw [Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self _ _)).mul
      (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))

lemma of_prod {s : Multiset ℂ} (h : ∀ z ∈ s, IsIntegral ℤ z)
    (he : IntegralPair s.prod) (hn : s.prod ≠ 0) {z : ℂ} (hz : z ∈ s) : IntegralPair z := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hz
  rw [Multiset.prod_cons] at he hn
  refine ⟨h z (Multiset.mem_cons_self _ _),?_⟩
  have ht := integral_prod (s:=t) (fun y hy => h y (Multiset.mem_cons_of_mem hy))
  have key : z⁻¹ = t.prod * (z * t.prod)⁻¹ := by
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (right_ne_zero_of_mul hn),one_mul]
  rw [key]
  exact ht.mul he.2

end IntegralPair
end Smyth
