import Smyth.RootUnits

/-!
# A rational number recovered from a positive real number

If x^d/c is a real algebraic unit for positive integers d,c, then for every
prime p the ratio v_p(c)/d depends on x alone. There is no need to fix an
embedding into an algebraic closure of a p-adic field.
-/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth


def Rate (p : ℕ) (x : ℝ) (v : ℚ) : Prop :=
  0 < x ∧ ∃ d c : ℕ, 0 < d ∧ 0 < c ∧
    IntegralPair ((x:ℂ)^d/(c:ℂ)) ∧ v = (padicValNat p c:ℚ)/d

namespace Rate
variable {p : ℕ} {x y : ℝ} {v w : ℚ}

lemma nat {c : ℕ} (hc : 0 < c) (p : ℕ) :
    Rate p (c:ℝ) (padicValNat p c : ℚ) := by
  refine ⟨by exact_mod_cast hc,1,c,by decide,hc,?_,by simp⟩
  have hc0 : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [pow_one,ofReal_natCast, div_self hc0]
  exact IntegralPair.one

lemma cross {d e c f : ℕ} (hx : 0 < x)
    (hc : 0 < c) (hf : 0 < f)
    (u : IntegralPair ((x:ℂ)^d/c)) (z : IntegralPair ((x:ℂ)^e/f)) :
    f^d = c^e := by
  have k := (u.pow e).div (z.pow d)
  have h : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hc0 : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hf0 : (f:ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  rw [div_pow,div_pow,← pow_mul,← pow_mul,mul_comm e d] at k
  apply IntegralPair.quotient_eq (pow_pos hf d) (pow_pos hc e)
  convert k using 1
  push_cast
  field_simp

variable [Fact p.Prime]

theorem unique (h : Rate p x v) (h' : Rate p x w) : v = w := by
  obtain ⟨hx,d,c,hd,hc,u,rfl⟩ := h
  obtain ⟨_,e,f,he,hf,z,rfl⟩ := h'
  have ht := congrArg (padicValNat p) (cross hx hc hf u z)
  rw [padicValNat.pow,padicValNat.pow] at ht
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (↑(padicValNat p c):ℚ),
    mul_comm (↑(padicValNat p f):ℚ)]
  exact_mod_cast ht.symm

theorem mul (h : Rate p x v) (h' : Rate p y w) : Rate p (x*y) (v+w) := by
  obtain ⟨hx,d,c,hd,hc,u,rfl⟩ := h
  obtain ⟨hy,e,f,he,hf,z,rfl⟩ := h'
  refine ⟨mul_pos hx hy,d*e,c^e*f^d,by positivity,by positivity,?_,?_⟩
  · have k := (u.pow e).mul (z.pow d)
    rw [div_pow,div_pow,div_mul_div_comm,← pow_mul,← pow_mul,mul_comm e d] at k
    push_cast
    rw [mul_pow]
    exact k
  · rw [padicValNat.mul (by positivity) (by positivity),padicValNat.pow,padicValNat.pow]
    push_cast
    field_simp

theorem tri_rate {q a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hd : q ∣ N) (hN : q+1 < N) :
    Rate p (tri ℂ N q a b).mahlerMeasure
      (((a:ℚ)*padicValNat p q)/(a+b:ℚ)) := by
  refine ⟨mahlerMeasure_pos_of_ne_zero (tri_monic _ _ _ _ ha).ne_zero,a+b,q^a,
    by omega,pow_pos hq _,?_,?_⟩
  · rw [Nat.cast_pow]
    exact tri_measure_unit ha hb hq hd hN
  · rw [padicValNat.pow];push_cast;rfl

theorem self_tri {a b N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : p ∣ N) (hN : p+1 < N) :
    Rate p (tri ℂ N p a b).mahlerMeasure ((a:ℚ)/(a+b:ℚ)) := by
  have hp : Nat.Prime p := Fact.out
  simpa only [padicValNat.self hp.one_lt,Nat.cast_one,mul_one] using
    (tri_rate (p:=p) ha hb hp.pos hd hN)

end Rate
end Smyth
