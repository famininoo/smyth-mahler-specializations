import Smyth.Local.Regular
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# A prime exceeding the coefficient bound is invisible to the measure

Use the reciprocal polynomial at nonzero roots. Powers of X and vanishing
constant terms therefore need no special normalization.
-/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth.Many.Local

variable {p : ℕ} [hp : Fact p.Prime] {P : ℤ[X]} {z : ℂ}

lemma int_unit {a : ℤ} (h : ¬p ∣ a.natAbs) : LocalUnit p (a:ℂ) := by
  have hz : a ≠ 0 := fun e => h (by simp [e])
  have hz' : (a:ℂ) ≠ 0 := by exact_mod_cast hz
  refine ⟨of_integral (isIntegral_intCast _),a.natAbs,h,?_⟩
  have e : (a.natAbs:ℂ) = (a:ℂ) ∨ (a.natAbs:ℂ) = -(a:ℂ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 a with ha|ha
    · left;rw [abs_of_nonneg ha]
    · right;rw [abs_of_nonpos ha,Int.cast_neg]
  rcases e with e|e
  · rw [e,mul_inv_cancel₀ hz'];exact isIntegral_one
  · rw [e,neg_mul,mul_inv_cancel₀ hz'];exact isIntegral_one.neg

lemma root_regular (hP : P ≠ 0) (h : P.leadingCoeff.natAbs < p)
    (he : P.eval₂ (Int.castRingHom ℂ) z = 0) : Regular p z := by
  have hi : IsIntegral ℤ ((P.leadingCoeff:ℂ)*z) :=
    (Int.castRingHom ℂ).isIntegralElem_leadingCoeff_mul P z he
  have hn := leadingCoeff_ne_zero.mpr hP
  have h0 : (P.leadingCoeff:ℂ) ≠ 0 := by exact_mod_cast hn
  have hv := (int_unit (p:=p) (a:=P.leadingCoeff)
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hn) h)).2.mul (of_integral hi)
  rwa [inv_mul_cancel_left₀ h0] at hv

lemma root_unit (hP : P ≠ 0) (h : ∀ n, (P.coeff n).natAbs < p)
    (hr : z ∈ (P.map (Int.castRingHom ℂ)).roots) (hz : z ≠ 0) : LocalUnit p z := by
  have he : (P.map (Int.castRingHom ℂ)).eval z = 0 := isRoot_of_mem_roots hr
  rw [eval_map] at he
  refine ⟨root_regular hP (h _) he,root_regular (mt reverse_eq_zero.mp hP) ?_ ?_⟩
  · rw [reverse_leadingCoeff];exact h _
  · let := invertibleOfNonzero hz
    simpa only [invOf_eq_inv] using
      (eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z P).mpr he

lemma upper_unit (s : Multiset ℂ) (h : ∀ z ∈ s, z ≠ 0 → LocalUnit p z) :
    LocalUnit p (upper s:ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp only [upper,Multiset.map_zero,Multiset.prod_zero,ofReal_one]
             exact of_pair IntegralPair.one
  | cons z s ih =>
    have hs := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [show upper (z ::ₘ s) = max 1 ‖z‖ * upper s by simp [upper]]
    by_cases he : ‖z‖ < 1
    · rw [max_eq_left he.le,one_mul];exact hs
    · have hz : z ≠ 0 := fun e => he (by simp [e])
      rw [max_eq_right (le_of_not_gt he),ofReal_mul]
      exact (h z (Multiset.mem_cons_self _ _) hz).norm.mul hs

theorem measure_unit (hP : P ≠ 0) (h : ∀ n, (P.coeff n).natAbs < p) :
    LocalUnit p ((P.map (Int.castRingHom ℂ)).mahlerMeasure:ℂ) := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,ofReal_mul,
    leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ) from
      Int.cast_injective), Int.coe_castRingHom]
  have hn := leadingCoeff_ne_zero.mpr hP
  exact (int_unit (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hn)
    (h P.natDegree))).norm.mul (upper_unit _ (fun _ hr => root_unit hP h hr))

end Smyth.Many.Local
