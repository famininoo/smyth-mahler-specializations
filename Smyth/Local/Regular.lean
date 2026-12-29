import Smyth.Rate
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Valuation rates unchanged by local units

All integrality assertions are over the integers inside the complex
numbers. Denominators are ordinary natural numbers prime to p.
-/

noncomputable section
open Polynomial Complex
namespace Smyth.Many.Local

def Regular (p : ℕ) (z : ℂ) : Prop := ∃ a : ℕ, ¬p ∣ a ∧ IsIntegral ℤ ((a:ℂ)*z)
def LocalUnit (p : ℕ) (z : ℂ) : Prop := Regular p z ∧ Regular p z⁻¹

variable {p : ℕ} [hp : Fact p.Prime] {x y : ℂ}

lemma of_integral (h : IsIntegral ℤ x) : Regular p x :=
  ⟨1,hp.out.not_dvd_one,by simpa⟩

lemma of_pair (h : IntegralPair x) : LocalUnit p x :=
  ⟨of_integral h.1,of_integral h.2⟩

lemma Regular.mul (hx : Regular p x) (hy : Regular p y) : Regular p (x*y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  refine ⟨a*b,fun h => (hp.out.dvd_mul.mp h).elim ha hb,?_⟩
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact he.mul hf

omit [Fact p.Prime] in
lemma Regular.norm (hx : Regular p x) : Regular p (‖x‖:ℂ) := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨a,ha,by simpa only [norm_mul,norm_natCast,ofReal_mul,ofReal_natCast] using
    IntegralPair.norm_int he⟩

omit [Fact p.Prime] in
lemma LocalUnit.norm (hx : LocalUnit p x) : LocalUnit p (‖x‖:ℂ) := by
  refine ⟨hx.1.norm,?_⟩
  rw [← ofReal_inv,← norm_inv]
  exact hx.2.norm

lemma LocalUnit.mul (hx : LocalUnit p x) (hy : LocalUnit p y) : LocalUnit p (x*y) :=
  ⟨hx.1.mul hy.1,by rw [mul_inv_rev];exact hy.2.mul hx.2⟩

lemma LocalUnit.div (hx : LocalUnit p x) (hy : LocalUnit p y) : LocalUnit p (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul ⟨hy.2,by rw [inv_inv];exact hy.1⟩

lemma LocalUnit.pow (hx : LocalUnit p x) (n : ℕ) : LocalUnit p (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact of_pair IntegralPair.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

omit [Fact p.Prime] in
lemma natural_divides {m n : ℕ} (hn : 0 < n) (h : IsIntegral ℤ ((m:ℂ)/(n:ℂ))) :
    n ∣ m := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hh : IsIntegral ℤ ((m:ℚ)/n) := (isIntegral_algebraMap_iff
    (algebraMap ℚ ℂ).injective).mp (by rw [map_div₀,map_natCast,map_natCast];exact h)
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  change (k:ℚ) = (m:ℚ)/n at hk
  have e := (eq_div_iff (by positivity : (n:ℚ) ≠ 0)).mp hk
  have e' : k * (n:ℤ) = m := by exact_mod_cast e
  exact_mod_cast (show (n:ℤ) ∣ m from ⟨k,by rw [mul_comm,e']⟩)

lemma Regular.val_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Regular p ((m:ℂ)/(n:ℂ))) : padicValNat p n ≤ padicValNat p m := by
  obtain ⟨a,ha,he⟩ := h
  have ha' : a ≠ 0 := fun e => ha (by rw [e];exact dvd_zero _)
  rw [← mul_div_assoc,← Nat.cast_mul] at he
  obtain ⟨k,hk⟩ := natural_divides hn he
  have hnz := mul_ne_zero ha' hm.ne'
  have hk' : k ≠ 0 := fun e => hnz (by rw [hk,e,mul_zero])
  have hf := congrArg (padicValNat p) hk
  rw [padicValNat.mul ha' hm.ne',padicValNat.mul hn.ne' hk',
    padicValNat.eq_zero_of_not_dvd ha] at hf
  omega

lemma LocalUnit.val_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : LocalUnit p ((m:ℂ)/(n:ℂ))) : padicValNat p m = padicValNat p n := by
  have he := h.2
  rw [inv_div] at he
  exact le_antisymm (he.val_le hn hm) (h.1.val_le hm hn)

/-- Equality after multiplication by local units preserves the rate at p. -/
theorem compare {a b X Y : ℝ} {r s : ℚ} (_hX : 0 < X) (hY : 0 < Y)
    (hx : LocalUnit p (X:ℂ)) (hy : LocalUnit p (Y:ℂ))
    (ha : Rate p a r) (hb : Rate p b s) (h : X*a = Y*b) : r = s := by
  obtain ⟨ha',d,c,hd,hc,hu,rfl⟩ := ha
  obtain ⟨hb',e,f,he,hf,hv,rfl⟩ := hb
  have hl := (hx.pow d).mul (of_pair (p:=p) hu)
  have hr := (hy.pow e).mul (of_pair (p:=p) hv)
  rw [← mul_div_assoc,← mul_pow,← ofReal_mul,h] at hl
  rw [← mul_div_assoc,← mul_pow,← ofReal_mul] at hr
  have hvv := (hl.pow e).div (hr.pow d)
  rw [div_pow,div_pow,← pow_mul,← pow_mul,mul_comm e d] at hvv
  have hq : LocalUnit p (((f^d:ℕ):ℂ)/((c^e:ℕ):ℂ)) := by
    convert hvv using 1
    simp only [Nat.cast_pow]
    have ht : ((Y*b:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (mul_pos hY hb').ne'
    field_simp
  have heq := hq.val_eq (pow_pos hf d) (pow_pos hc e)
  rw [padicValNat.pow,padicValNat.pow] at heq
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (↑(padicValNat p c):ℚ),
    mul_comm (↑(padicValNat p f):ℚ)]
  exact_mod_cast heq.symm

end Smyth.Many.Local
