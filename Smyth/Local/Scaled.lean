import Smyth.Marker

/-! # Pair measurements with a variable dominating coefficient -/
noncomputable section
open Polynomial
namespace Smyth.Many.Local

variable {c₀ p q : ℕ}

lemma gap (hc₀ : 3 ≤ c₀) (hp : Nat.Prime p) : p+1 < c₀*p :=
  (Many.step hp).trans_le (Nat.mul_le_mul_right _ (by omega))

lemma corner (hc₀ : 3 ≤ c₀) (hp : Nat.Prime p) (a b : ℕ) :
    ∃ c : ℕ, 0 < c ∧ Real.exp (avg (dir (c₀*p) p a b)) = c := by
  let i := (0:ℕ)^a
  let j := (0:ℕ)^b
  have ha : i ≤ 1 := pow_le_one₀ (by decide) (by decide)
  have hb : j ≤ 1 := pow_le_one₀ (by decide) (by decide)
  have h : i+p*j < c₀*p := by
    have hv : p*j ≤ p := by simpa using Nat.mul_le_mul_left p hb
    have := gap hc₀ hp
    omega
  let c := c₀*p - (i+p*j)
  have hc : 0 < c := by unfold c; omega
  have he : coeff (c₀*p) p ((0:ℂ)^a) ((0:ℂ)^b) = (c:ℂ) := by
    unfold coeff c
    rw [Nat.cast_sub h.le]
    unfold i j
    push_cast
    rfl
  refine ⟨c,hc,?_⟩
  rw [avg_nonneg (gap hc₀ hp),he,Complex.norm_natCast,Real.exp_log (by exact_mod_cast hc)]

def measuredFactor (c₀ p : ℕ) (u v : ℤ) : ℝ :=
  Real.exp (avg (dir (c₀*p) p u v))

lemma measuredFactor_neg (c₀ p : ℕ) (u v : ℤ) :
    measuredFactor c₀ p (-u) (-v) = measuredFactor c₀ p u v := by
  unfold measuredFactor
  rw [avg_neg]

theorem inactive (hc₀ : 3 ≤ c₀) (hp : Nat.Prime p) {u v : ℤ} (huv : 0 ≤ u*v) :
    ∃ c : ℕ, 0 < c ∧ measuredFactor c₀ p u v = c := by
  rcases mul_nonneg_iff.mp huv with h|h
  · simpa only [measuredFactor,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2] using
      corner hc₀ hp u.toNat v.toNat
  · rw [← measuredFactor_neg]
    simpa only [measuredFactor,Int.toNat_of_nonneg (neg_nonneg.mpr h.1),
      Int.toNat_of_nonneg (neg_nonneg.mpr h.2)] using corner hc₀ hp (-u).toNat (-v).toNat

lemma active_formula (_hp : Nat.Prime p) {u v : ℤ} (huv : u*v < 0) :
    measuredFactor c₀ p u v = (tri ℂ (c₀*p) p u.natAbs v.natAbs).mahlerMeasure := by
  have e {a b : ℤ} (ha : 0 < a) (hb : b < 0) :
      measuredFactor c₀ p a b = (tri ℂ (c₀*p) p a.natAbs b.natAbs).mahlerMeasure := by
    have h1 : (a.natAbs:ℤ) = a := by omega
    have h2 : -(b.natAbs:ℤ) = b := by omega
    have h := avg_pos_neg (c₀*p) p a.natAbs b.natAbs
    rw [h1,h2] at h
    rw [measuredFactor,h,logMahlerMeasure_eq_log_MahlerMeasure,Real.exp_log
      (mahlerMeasure_pos_of_ne_zero (tri_monic _ _ _ _ (by omega)).ne_zero)]
  rcases mul_neg_iff.mp huv with h|h
  · exact e h.1 h.2
  · rw [← measuredFactor_neg,e (by omega) (by omega)]
    simp

theorem detect (hc₀ : 3 ≤ c₀) (hp : Nat.Prime p) (hq : Nat.Prime q) (u v : ℤ) :
    ∃ n : ℕ, Rate q (measuredFactor c₀ p u v)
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
      exact Rate.self_tri ha hb (dvd_mul_left _ _) (gap hc₀ hq)
    · rename_i he
      have he' : ¬ q ∣ p := by
        intro hd
        exact he ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
      simpa [padicValNat.eq_zero_of_not_dvd he'] using
        (Rate.tri_rate (p:=q) ha hb hp.pos (dvd_mul_left _ _) (gap hc₀ hp))
  · obtain ⟨c,hc,hv⟩ := inactive hc₀ hp h
    exact ⟨padicValNat q c,by simpa [hv,weight_zero h] using Rate.nat hc q⟩


variable {ι : Type}

def term (c₀ : ℕ) (p : Test ι → Nat.Primes) (u : ι → ℤ) (t : Test ι) : ℝ :=
  measuredFactor c₀ (p t).val (first u t) (second u t)

variable [Fintype ι]

def encoded (c₀ : ℕ) (p : Test ι → Nat.Primes) (u : ι → ℤ) : ℝ := ∏ t, term c₀ p u t

lemma marker (hc₀ : 3 ≤ c₀) (p : Test ι → Nat.Primes) (hp : Function.Injective p) (u : ι → ℤ)
    (t : Test ι) :
    ∃ n : ℕ, Rate (p t).val (encoded c₀ p u) (n + signal u t) := by
  classical
  have : Fact (p t).val.Prime := ⟨(p t).property⟩
  have h (i : Test ι) : ∃ n : ℕ, Rate (p t).val (term c₀ p u i)
      (n + if (p i).val = (p t).val then signal u i else 0) :=
    detect hc₀ (p i).property (p t).property (first u i) (second u i)
  choose n hn using h
  have hr := rate_prod Finset.univ _ _ hn
  have e (i : Test ι) : (p i).val = (p t).val ↔ i = t :=
    ⟨fun he => hp (Subtype.ext he),fun he => by rw [he]⟩
  refine ⟨∑ i, n i,?_⟩
  simpa only [encoded,Finset.sum_add_distrib,e,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Nat.cast_sum] using hr

end Smyth.Many.Local
