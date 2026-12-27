import Smyth.Weights

/-! # Recovering a primitive integer row from all signed pair weights. -/
noncomputable section
open Polynomial
namespace Smyth
namespace Many


def share (b : Bool) (x y : ℤ) := weight x (if b then -y else y)

lemma positive_share {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    weight x (-y) = (x:ℚ)/(x+y:ℚ) := by
  have he (t : ℤ) (ht : 0 < t) : (t.natAbs:ℚ) = t := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
      (by omega : (t.natAbs:ℤ) = t)
  rw [weight,if_pos (mul_neg_of_pos_of_neg hx (neg_neg_of_pos hy)), Int.natAbs_neg,portion,
    he x hx,he y hy]

lemma share_cross {x y z w : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : weight x (-y) = weight z (-w)) : x*w = z*y := by
  have hw : 0 < w := by
    have hl : z * (-w) < 0 := weight_pos.mp (he ▸
      (weight_pos.mpr (mul_neg_of_pos_of_neg hx (neg_neg_of_pos hy))))
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_right hl hz.le)
  rw [positive_share hx hy,positive_share hz hw,
    div_eq_div_iff (by positivity) (by positivity)] at he
  exact_mod_cast (show (x:ℚ)*w = (z:ℚ)*y by linarith)

lemma self_support {x : ℤ} : 0 < share true x x ↔ x ≠ 0 := by
  rw [share,if_pos rfl,weight_pos,mul_neg,neg_lt_zero,← sq,sq_pos_iff]

variable {ι : Type} {u v : ι → ℤ}

def EqualTests (u v : ι → ℤ) : Prop := ∀ i j b, share b (u i) (u j) = share b (v i) (v j)

lemma EqualTests.same_zero (h : EqualTests u v) (i : ι) : u i = 0 ↔ v i = 0 := by
  have e : u i ≠ 0 ↔ v i ≠ 0 := by rw [← self_support,← self_support,h]
  exact not_iff_not.mp e

lemma EqualTests.cross (h : EqualTests u v) (i : ι) (hu : 0 < u i) (hv : 0 < v i) (j : ι) :
    u i * v j = v i * u j := by
  rcases lt_trichotomy 0 (u j) with hp|he|hn
  · exact share_cross hu hp hv (h i j true)
  · rw [(h.same_zero j).mp he.symm,←he,mul_zero,mul_zero]
  · have ee : weight (u i) (- -u j) = weight (v i) (- -v j) := by
      simpa only [neg_neg] using (show weight (u i) (u j) = weight (v i) (v j) from h i j false)
    simpa only [mul_neg,neg_inj] using share_cross hu (neg_pos.mpr hn) hv ee

variable [Fintype ι]

def Primitive (u : ι → ℤ) : Prop := ∃ c : ι → ℤ, ∑ i, c i * u i = 1

lemma dvd_from_cross (hp : Primitive u) {i : ι} (h : ∀ j, u i * v j = v i * u j) :
    u i ∣ v i := by
  obtain ⟨c,hc⟩ := hp
  refine ⟨∑ j, c j * v j,?_⟩
  calc
    v i = v i * ∑ j, c j * u j := by rw [hc,mul_one]
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [mul_left_comm,← h j,mul_left_comm])

variable [LinearOrder ι]

def Normal (u : ι → ℤ) : Prop :=
  u = 0 ∨ Primitive u ∧ ∃ i, 0 < u i ∧ ∀ j < i, u j = 0

theorem EqualTests.rows_eq (h : EqualTests u v) (hu : Normal u) (hv : Normal v) : u = v := by
  rcases hu with rfl|⟨pu,i,hi,hui⟩
  · funext j; exact ((h.same_zero j).mp rfl).symm
  rcases hv with rfl|⟨pv,j,hj,hvj⟩
  · exact (hi.ne' ((h.same_zero i).mpr rfl)).elim
  have e : i = j := by
    rcases lt_trichotomy i j with he|he|he
    · exact (hi.ne' ((h.same_zero i).mpr (hvj i he))).elim
    · exact he
    · exact (hj.ne' ((h.same_zero j).mp (hui j he))).elim
  subst j
  have hcross := h.cross i hi hj
  have h1 := dvd_from_cross pu hcross
  have h2 := dvd_from_cross (v:=u) (i:=i) pv (fun l => (hcross l).symm)
  have he : u i = v i := by
    have eq := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)
    omega
  ext j
  apply mul_left_cancel₀ hi.ne'
  rw [he,← hcross,he]

end Many
end Smyth
