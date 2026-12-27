import Smyth.Means
import Smyth.Slopes

/-!
# One prime records a signed pair of coordinates

This argument works with arbitrary integer exponents. No coprimality is
required in the detection step. Use v_p modulo the ordinary integers.
-/
noncomputable section
open Polynomial
namespace Smyth
namespace Many


def weight (u v : ℤ) : ℚ :=
  if u * v < 0 then portion u.natAbs v.natAbs else 0

lemma weight_bounds (u v : ℤ) : 0 ≤ weight u v ∧ weight u v < 1 := by
  unfold weight
  split
  · rename_i h
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h.ne
    have e := portion_open (Int.natAbs_pos.mpr hu) (Int.natAbs_pos.mpr hv)
    exact ⟨e.1.le,e.2⟩
  · exact ⟨le_rfl,zero_lt_one⟩

lemma weight_pos {u v : ℤ} : 0 < weight u v ↔ u * v < 0 := by
  unfold weight
  split
  · rename_i h
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h.ne
    exact iff_of_true (portion_open (Int.natAbs_pos.mpr hu) (Int.natAbs_pos.mpr hv)).1 h
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

lemma weight_neg (u v : ℤ) : weight (-u) (-v) = weight u v := by simp [weight]

lemma weight_zero {u v : ℤ} (h : 0 ≤ u * v) : weight u v = 0 := by
  simp [weight,not_lt.mpr h]

variable {p q : ℕ}

lemma step (hp : Nat.Prime p) : p+1 < 2*p := by have := hp.one_lt; omega

lemma corner (hp : Nat.Prime p) (a b : ℕ) :
    ∃ c : ℕ, 0 < c ∧ Real.exp (avg (dir (2*p) p a b)) = c := by
  let i := (0:ℕ)^a
  let j := (0:ℕ)^b
  have ha : i ≤ 1 := pow_le_one₀ (by decide) (by decide)
  have hb : j ≤ 1 := pow_le_one₀ (by decide) (by decide)
  have h : i+p*j < 2*p := by
    have hv : p*j ≤ p := by simpa using Nat.mul_le_mul_left p hb
    have := hp.one_lt
    omega
  let c := 2*p - (i+p*j)
  have hc : 0 < c := by unfold c; omega
  have he : coeff (2*p) p ((0:ℂ)^a) ((0:ℂ)^b) = (c:ℂ) := by
    unfold coeff c
    rw [Nat.cast_sub h.le]
    unfold i j
    push_cast
    rfl
  refine ⟨c,hc,?_⟩
  rw [avg_nonneg (step hp),he,Complex.norm_natCast,Real.exp_log (by exact_mod_cast hc)]

def measuredFactor (p : ℕ) (u v : ℤ) : ℝ :=
  Real.exp (avg (dir (2*p) p u v))

lemma measuredFactor_neg (p : ℕ) (u v : ℤ) :
    measuredFactor p (-u) (-v) = measuredFactor p u v := by
  unfold measuredFactor
  rw [avg_neg]

theorem inactive (hp : Nat.Prime p) {u v : ℤ} (huv : 0 ≤ u*v) :
    ∃ c : ℕ, 0 < c ∧ measuredFactor p u v = c := by
  rcases mul_nonneg_iff.mp huv with h|h
  · simpa only [measuredFactor,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2] using
      corner hp u.toNat v.toNat
  · rw [← measuredFactor_neg]
    simpa only [measuredFactor,Int.toNat_of_nonneg (neg_nonneg.mpr h.1),
      Int.toNat_of_nonneg (neg_nonneg.mpr h.2)] using corner hp (-u).toNat (-v).toNat

lemma active_formula (_hp : Nat.Prime p) {u v : ℤ} (huv : u*v < 0) :
    measuredFactor p u v = (tri ℂ (2*p) p u.natAbs v.natAbs).mahlerMeasure := by
  have e {a b : ℤ} (ha : 0 < a) (hb : b < 0) :
      measuredFactor p a b = (tri ℂ (2*p) p a.natAbs b.natAbs).mahlerMeasure := by
    have h1 : (a.natAbs:ℤ) = a := by omega
    have h2 : -(b.natAbs:ℤ) = b := by omega
    have h := avg_pos_neg (2*p) p a.natAbs b.natAbs
    rw [h1,h2] at h
    rw [measuredFactor,h,logMahlerMeasure_eq_log_MahlerMeasure,Real.exp_log
      (mahlerMeasure_pos_of_ne_zero (tri_monic _ _ _ _ (by omega)).ne_zero)]
  rcases mul_neg_iff.mp huv with h|h
  · exact e h.1 h.2
  · rw [← measuredFactor_neg,e (by omega) (by omega)]
    simp

theorem detect (hp : Nat.Prime p) (hq : Nat.Prime q) (u v : ℤ) :
    ∃ n : ℕ, Rate q (measuredFactor p u v)
      (n + if p = q then weight u v else 0) := by
  have : Fact q.Prime := ⟨hq⟩
  rcases lt_or_ge (u*v) 0 with h|h
  · obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h.ne
    have ha := Int.natAbs_pos.mpr hu
    have hb := Int.natAbs_pos.mpr hv
    refine ⟨0,?_⟩
    rw [active_formula hp h,Nat.cast_zero,zero_add,weight,if_pos h]
    split
    · rename_i he
      subst p
      exact Rate.self_tri ha hb (dvd_mul_left _ _) (step hq)
    · rename_i he
      have he' : ¬ q ∣ p := by
        intro hd
        exact he ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
      simpa [padicValNat.eq_zero_of_not_dvd he'] using
        (Rate.tri_rate (p:=q) ha hb hp.pos (dvd_mul_left _ _) (step hp))
  · obtain ⟨c,hc,hv⟩ := inactive hp h
    exact ⟨padicValNat q c,by simpa [hv,weight_zero h] using Rate.nat hc q⟩

end Many
end Smyth
