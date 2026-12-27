import Smyth.Rate

/-! # Reading a primitive slope from the fractional part of a rational number. -/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth

structure Slope where
  a : ℕ
  b : ℕ
  ha : 0 < a
  hb : 0 < b
  cop : a.Coprime b

def portion (a b : ℕ) : ℚ := (a:ℚ)/((a:ℚ)+b)

lemma portion_open {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < portion a b ∧ portion a b < 1 := by
  unfold portion
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by simp [hb])

def Slope.ratio (s : Slope) : ℚ := portion s.a s.b

lemma Slope.bounds (s : Slope) : 0 < s.ratio ∧ s.ratio < 1 :=
  portion_open s.ha s.hb

lemma Slope.inj {s t : Slope} (he : s.ratio = t.ratio) : s = t := by
  obtain ⟨a,b,ha,hb,g⟩ := s
  obtain ⟨c,d,hc,hd,h⟩ := t
  change (a:ℚ)/(a+b:ℚ) = (c:ℚ)/(c+d:ℚ) at he
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have e : a*d = c*b := by
    have e' : (a:ℚ)*d = (c:ℚ)*b := by linarith
    exact_mod_cast e'
  have ac : a = c := Nat.dvd_antisymm
    (g.dvd_mul_right.mp (by rw [←e];exact dvd_mul_right _ _))
    (h.dvd_mul_right.mp (by rw [e];exact dvd_mul_right _ _))
  subst c
  have db := Nat.eq_of_mul_eq_mul_left ha e
  subst d
  rfl

lemma split_rate {m n : ℕ} {x y : ℚ} (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (he : (m:ℚ)+x = (n:ℚ)+y) : m = n ∧ x = y := by
  have h : m = n := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hl : (m:ℚ)+1 ≤ n := by exact_mod_cast h
      linarith
    · have hl : (n:ℚ)+1 ≤ m := by exact_mod_cast h
      linarith
  exact ⟨h,by rw [h] at he; exact add_left_cancel he⟩

lemma no_integer {s : Slope} {n c : ℕ} (h : (n:ℚ) + s.ratio = c) : False := by
  have hn := split_rate ⟨s.bounds.1.le,s.bounds.2⟩ (x:=s.ratio) (y:=0) (n:=c)
     ⟨le_rfl,zero_lt_one⟩ (h.trans (add_zero _).symm)
  exact s.bounds.1.ne' hn.2

end Smyth
