import Smyth.Plane
import Smyth.Recover
/-! # Representatives of the two-coordinate images, and their signatures. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

variable {κ : Type} [Fintype κ]


inductive Shape where
  | plane
  | vertical (b : Bool)
  | slope (a b : ℤ) (ha : 0 < a)

namespace Shape

def scope : Shape → Set Plane
  | .plane => Set.univ
  | .vertical b => Set.range (ray 0 (if b then 1 else 0))
  | .slope a b _ => Set.range (ray a b)

def zeroX : Shape → Prop
  | .vertical _ => True
  | _ => False

def zeroY : Shape → Prop
  | .plane => False
  | .vertical b => b = false
  | .slope _ b _ => b = 0

def bit : Shape → Bool → ℚ
  | .slope a b _, e => share e a b
  | _, _ => 0

lemma bounds (d : Shape) (e : Bool) : 0 ≤ d.bit e ∧ d.bit e < 1 := by
  cases d with
  | plane | vertical => exact ⟨le_rfl,zero_lt_one⟩
  | slope a b h => exact weight_bounds _ _

lemma pos_bit {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ e, 0 < bit (.slope a b ha) e := by
  rcases lt_or_gt_of_ne hb with h|h
  · exact ⟨false,weight_pos.mpr (mul_neg_of_pos_of_neg ha h)⟩
  · exact ⟨true,weight_pos.mpr (mul_neg_of_pos_of_neg ha (neg_neg_of_pos h))⟩

lemma bit_cross {a b c d : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hz : b = 0 ↔ d = 0)
    (h : ∀ e, share e a b = share e c d) : a*d = c*b := by
  rcases lt_trichotomy 0 b with hp|he|hn
  · exact share_cross ha hp hc (h true)
  · rw [hz.mp he.symm,←he,mul_zero,mul_zero]
  · have eq : weight a (- -b) = weight c (- -d) := by
      simpa only [neg_neg] using (show weight a b = weight c d from h false)
    simpa only [mul_neg,neg_inj] using share_cross ha (neg_pos.mpr hn) hc eq

lemma same {c d : Shape} (hx : c.zeroX ↔ d.zeroX) (hy : c.zeroY ↔ d.zeroY)
    (he : ∀ e, c.bit e = d.bit e) : c.scope = d.scope := by
  cases c with
  | plane =>
    cases d with
    | plane => rfl
    | vertical => exact (hx.mpr trivial).elim
    | slope a b ha =>
      obtain ⟨s,hs⟩ := pos_bit ha (show b ≠ 0 from fun e => hy.mpr e)
      exact (hs.ne (he s)).elim
  | vertical b =>
    cases d with
    | plane | slope => exact (hx.mp trivial).elim
    | vertical b' =>
      change b = false ↔ b' = false at hy
      cases b <;> cases b' <;> simp_all
  | slope a b ha =>
    cases d with
    | plane =>
      obtain ⟨s,hs⟩ := pos_bit ha (show b ≠ 0 from fun e => hy.mp e)
      exact (hs.ne' (he s)).elim
    | vertical => exact (hx.mpr trivial).elim
    | slope c d hc =>
      have h := bit_cross ha hc (b:=b) (d:=d) hy he
      exact Set.Subset.antisymm (ray_le hc.ne' h.symm) (ray_le ha.ne' h)

end Shape

structure Shows (u v : κ → ℤ) (d : Shape) : Prop where
  image : Set.range (pair u v) = d.scope
  x : u = 0 ↔ d.zeroX
  y : v = 0 ↔ d.zeroY
  self : u = v → (u = 0 ↔ d.bit true = 0)

lemma some_coord {u : κ → ℤ} (h : u ≠ 0) : ∃ i, u i ≠ 0 := by
  by_contra! h'
  exact h (funext h')

theorem choose_shape (u v : κ → ℤ) : ∃ d, Shows u v d := by
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · subst v
      refine ⟨.vertical false,?_,by simp [Shape.zeroX],by simp [Shape.zeroY],
        fun _ => by simp [Shape.bit]⟩
      change Set.range (pair (0:κ → ℤ) 0) = Set.range (ray 0 0)
      ext z
      constructor <;> rintro ⟨x,rfl⟩ <;> exact ⟨0,by simp [pair,linear,ray]⟩
    obtain ⟨i,hi⟩ := some_coord hv
    exact ⟨.vertical true,line_on_axis v i hi,by simp [Shape.zeroX],
      by simp [Shape.zeroY,hv],fun _ => by simp [Shape.bit]⟩
  obtain ⟨i,hi⟩ := some_coord hu
  by_cases h : ∀ j, u i * v j = u j * v i
  · have hz : v = 0 ↔ v i = 0 := by
      constructor
      · rintro rfl; rfl
      · intro hv
        ext j
        exact (mul_eq_zero.mp ((h j).trans (by rw [hv,mul_zero]))).resolve_left hi
    have e := line_of_minor_zero u v i hi h
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · refine ⟨.slope (-(u i)) (-(v i)) (neg_pos.mpr hneg),
        e.trans (ray_reverse _ _).symm,by simp [Shape.zeroX,hu],by simpa [Shape.zeroY] using hz,?_⟩
      rintro rfl
      simp only [hu,Shape.bit,false_iff]
      exact (self_support.mpr (neg_ne_zero.mpr hi)).ne'
    · refine ⟨.slope (u i) (v i) hpos,e,by simp [Shape.zeroX,hu],hz,?_⟩
      rintro rfl
      simp only [hu,Shape.bit,false_iff]
      exact (self_support.mpr hi).ne'
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have hv : v ≠ 0 := by rintro rfl; simp at hj
    have he : u ≠ v := by rintro rfl; exact hj (mul_comm _ _)
    exact ⟨.plane,plane_of_minor_ne u v i j hj,by simp [Shape.zeroX,hu],
      by simp [Shape.zeroY,hv],fun h => (he h).elim⟩

end Smyth.Many
