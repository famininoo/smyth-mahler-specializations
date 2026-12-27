import Smyth.Trinomial
import Smyth.Units
/-!
# An algebraic unit attached to a Mahler measure

No extension of a prime-adic valuation has to be chosen.  Normalized powers
of the roots are integral, and their product is a sign, so each is a unit.
-/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth

variable {a b p N : ℕ}

lemma prod_scaled (s : Multiset ℂ) (d : ℕ) (r : ℂ) :
    (s.map (fun x => x^d/r)).prod = s.prod^d/r^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.prod_cons,Multiset.card_cons,
      mul_pow,pow_succ']
    ring

lemma tri_scaled (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (N : ℕ) :
    ((tri ℂ N p a b).roots.map (fun z => z^(a+b)/(p:ℂ))).prod =
      ((-1:ℂ)^(a+b))^(a+b) := by
  have hv := (IsAlgClosed.splits (tri ℂ N p a b)).coeff_zero_eq_prod_roots_of_monic
    (tri_monic _ _ _ _ ha)
  rw [tri_constant _ _ _ hb,tri_degree _ _ _ ha] at hv
  have he : (tri ℂ N p a b).roots.prod = (-1:ℂ)^(a+b) * (p:ℂ) := by
    calc
      _ = (-1:ℂ)^(a+b) * ((-1:ℂ)^(a+b) * (tri ℂ N p a b).roots.prod) := by
        rw [← mul_assoc,← mul_pow]; simp
      _ = _ := congrArg ((-1:ℂ)^(a+b) * ·) hv.symm
  rw [prod_scaled,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    tri_degree _ _ _ ha,he,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))]

lemma tri_integral (ha : 0 < a) (b N p : ℕ) {z : ℂ} (hz : z ∈ (tri ℂ N p a b).roots) :
    IsIntegral ℤ z := by
  refine ⟨tri ℤ N p a b,tri_monic _ _ _ _ ha,?_⟩
  rw [← eval_map,tri_map]
  exact isRoot_of_mem_roots hz

lemma tri_root_unit (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hdiv : p ∣ N)
    {z : ℂ} (hz : z ∈ (tri ℂ N p a b).roots) :
    IntegralPair (z^(a+b)/(p:ℂ)) := by
  have hprod := tri_scaled ha hb hp N
  apply IntegralPair.of_prod _ _ _ (Multiset.mem_map_of_mem _ hz :
    (z^(a+b)/(p:ℂ)) ∈ (tri ℂ N p a b).roots.map (fun y => y^(a+b)/(p:ℂ)))
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hx
    have hr0 : (tri ℂ N p a b).eval r = 0 := isRoot_of_mem_roots hr
    rw [tri_eval,sub_eq_zero] at hr0
    obtain ⟨c,rfl⟩ := hdiv
    have he : r^(a+b)/(p:ℂ) = (c:ℂ)*r^b-1 := by
      rw [hr0,Nat.cast_mul]
      have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
    rw [he]
    exact ((isIntegral_natCast c).mul ((tri_integral ha b _ p hr).pow b)).sub isIntegral_one
  · rw [hprod]
    have he : IntegralPair (-1) := ⟨isIntegral_one.neg,by simp;exact isIntegral_one⟩
    exact (he.pow _).pow _
  · rw [hprod]
    exact pow_ne_zero _ (pow_ne_zero _ (by norm_num))

lemma tri_root_real_unit (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hdiv : p ∣ N)
    {z : ℂ} (hz : z ∈ (tri ℂ N p a b).roots) :
    IntegralPair ((‖z‖:ℂ)^(a+b)/(p:ℂ)) := by
  simpa only [norm_div,norm_pow,norm_natCast,ofReal_div,ofReal_pow,ofReal_natCast] using
    (tri_root_unit ha hb hp hdiv hz).norm

def upper (s : Multiset ℂ) : ℝ := (s.map (fun z => max 1 ‖z‖)).prod

lemma scaled_upper {s : Multiset ℂ} (d : ℕ) {q : ℂ}
    (h : ∀ z ∈ s, IntegralPair ((‖z‖:ℂ)^d/q)) :
    IntegralPair ((upper s : ℂ)^d/q^(s.card - inside s)) := by
  induction s using Multiset.induction_on with
  | empty => simpa [upper,inside] using IntegralPair.one
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ht := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have hc : inside s ≤ s.card := Multiset.card_le_card (Multiset.filter_le _ _)
    rw [show upper (z ::ₘ s) = max 1 ‖z‖ * upper s by simp [upper], Multiset.card_cons]
    by_cases he : ‖z‖ < 1
    · rw [max_eq_left he.le,one_mul,show inside (z ::ₘ s) = inside s + 1 by simp [inside,he],
        Nat.add_sub_add_right]
      exact ht
    · rw [max_eq_right (le_of_not_gt he),show inside (z ::ₘ s) = inside s by simp [inside,he],
        show s.card+1-inside s = 1+(s.card-inside s) by omega,ofReal_mul,mul_pow,pow_add,pow_one,
        ← div_mul_div_comm]
      exact hz.mul ht

theorem tri_measure_unit (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hdiv : p ∣ N)
    (hN : p+1 < N) :
    IntegralPair (((tri ℂ N p a b).mahlerMeasure:ℂ)^(a+b)/(p:ℂ)^a) := by
  have h := scaled_upper (s := (tri ℂ N p a b).roots) (a+b) (q:=(p:ℂ))
    (fun _ hz => tri_root_real_unit ha hb hp hdiv hz)
  rw [tri_count ha b hN, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    tri_degree _ _ _ ha, Nat.add_sub_cancel] at h
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,(tri_monic ℂ N p b ha).leadingCoeff,
    norm_one,one_mul]
  exact h

end Smyth
