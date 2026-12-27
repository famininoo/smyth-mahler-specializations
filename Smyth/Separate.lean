import Smyth.Pair
import Smyth.Slopes

/-!
# Injectivity on all saturated Hermite forms with two columns

With zero rows suppressed, the rank-zero and rank-two forms are unique.
In rank one the leftmost nonzero entry is positive and the row primitive.
-/

noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth


inductive Form2
  | point
  | horizontal
  | vertical
  | plane
  | line (neg : Bool) (s : Slope)

def lineValue (neg : Bool) (s : Slope) : ℝ :=
  atLine s.a (if neg then -(s.b:ℤ) else s.b)

def measured : Form2 → ℝ
  | .point => atLine 0 0
  | .horizontal => atLine 1 0
  | .vertical => atLine 0 1
  | .plane => fullIntegral
  | .line neg s => lineValue neg s

def offset (neg : Bool) : ℕ := if neg then 3 else 2

lemma to_M {q : ℂ[X]} (hq : q.Monic) : Real.exp q.logMahlerMeasure = q.mahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure,Real.exp_log (mahlerMeasure_pos_of_ne_zero hq.ne_zero)]

theorem line_rate (neg : Bool) (s : Slope) :
    Rate 2 (Real.exp (lineValue neg s)) ((offset neg:ℚ) + s.ratio) := by
  have h₄ : Rate 2 4 2 := by
    have h := Rate.nat (by decide : 0 < 2^2) 2
    rw [padicValNat.prime_pow] at h
    norm_num at h
    exact h
  have h₈ : Rate 2 8 3 := by
    have h := Rate.nat (by decide : 0 < 2^3) 2
    rw [padicValNat.prime_pow] at h
    norm_num at h
    exact h
  cases neg with
  | false =>
    change Rate _ (Real.exp (atLine s.a s.b)) _
    rw [line_add,avg_pos_pos (by decide) s.ha s.hb,avg_pos_neg,Real.exp_add,
      Real.exp_log (by norm_num),to_M (tri_monic _ _ _ _ s.ha)]
    norm_num [offset]
    exact h₄.mul (Rate.self_tri s.ha s.hb (by decide) (by decide))
  | true =>
    change Rate _ (Real.exp (atLine s.a (-(s.b:ℤ)))) _
    rw [line_add,neg_neg,avg_pos_pos (by decide) s.ha s.hb,avg_pos_neg,Real.exp_add,
      Real.exp_log (by norm_num),to_M (tri_monic _ _ _ _ s.ha),
      mul_comm]
    norm_num [offset]
    exact h₈.mul (Rate.self_tri s.ha s.hb (by decide) (by decide))

theorem line_inj {i j : Bool} {s t : Slope} (h : lineValue i s = lineValue j t) :
    i = j ∧ s = t := by
  have r := line_rate i s
  rw [h] at r
  obtain ⟨e,q⟩ := split_rate ⟨s.bounds.1.le,s.bounds.2⟩ ⟨t.bounds.1.le,t.bounds.2⟩
    (r.unique (line_rate j t))
  refine ⟨?_,Slope.inj q⟩
  cases i <;> cases j <;> first | rfl | contradiction

theorem line_ne_nat (i : Bool) (s : Slope) {n : ℕ} (hn : 0 < n) :
    lineValue i s ≠ Real.log (n:ℝ) := by
  intro h
  have r := line_rate i s
  rw [h,Real.exp_log (by exact_mod_cast hn)] at r
  exact no_integer (r.unique (Rate.nat hn 2))

theorem line_exclusions (i : Bool) (s : Slope) :
    lineValue i s ≠ Real.log 5 ∧ lineValue i s ≠ Real.log 12 ∧
    lineValue i s ≠ Real.log 21 ∧ lineValue i s ≠ Real.log 32 := by
  exact ⟨by simpa using line_ne_nat i s (by decide : 0 < 5),
    by simpa using line_ne_nat i s (by decide : 0 < 12),
    by simpa using line_ne_nat i s (by decide : 0 < 21),
    by simpa using line_ne_nat i s (by decide : 0 < 32)⟩

theorem smyth_two : Function.Injective measured := by
  intro i j h
  cases i <;> cases j <;> first | rfl | skip
  all_goals simp only [measured,at_origin,at_x,at_y,full_value] at h
  all_goals first
    | obtain ⟨rfl,rfl⟩ := line_inj h; rfl
    | exact ((line_exclusions _ _).1 h).elim
    | exact ((line_exclusions _ _).2.1 h).elim
    | exact ((line_exclusions _ _).2.2.1 h).elim
    | exact ((line_exclusions _ _).2.2.2 h).elim
    | exact ((line_exclusions _ _).1 h.symm).elim
    | exact ((line_exclusions _ _).2.1 h.symm).elim
    | exact ((line_exclusions _ _).2.2.1 h.symm).elim
    | exact ((line_exclusions _ _).2.2.2 h.symm).elim
    | have e := congrArg Real.exp h; norm_num [Real.exp_log] at e

end Smyth
