import Smyth.Spectral.Compare

/-! Low rank and low corank. Character tests distinguish low-corank
matrices from all others. Prime markers distinguish two low-rank images. -/
noncomputable section
open Finset Smyth.Many MeasureTheory MeasureTheory.Measure
namespace Smyth.Spec

variable {κ ρ ι : Type} [Fintype ι] {A : Columns κ ι} {B : Columns ρ ι}

/-- All two-by-two minors vanish. -/
def Low (A : Columns κ ι) : Prop :=
  ∀ i j r s, A i r * A j s = A i s * A j r

/-- The integer kernel has rank at most one. -/
def Thin (A : Columns κ ι) : Prop :=
  ∀ x y, Hit A x → Hit A y → x ≠ 0 →
    ∃ a b : ℤ, b ≠ 0 ∧ a • x = b • y

def rowMap (u : ι → ℤ) : Columns Unit ι := fun i _ => u i

lemma row_hit (u : ι → ℤ) (x : Vec ι) :
    Hit (rowMap u) x ↔ ∑ i, x i * u i = 0 := by
  unfold Hit
  rw [funext_iff]
  simp [imageVec_apply,rowMap]

lemma low_row (h : Low A) : ∃ u, Same A (rowMap u) := by
  by_cases hz : ∀ i j, A i j = 0
  · refine ⟨0,fun x => ?_⟩
    rw [row_hit,Hit,funext_iff]
    simp [imageVec_apply,hz]
  push Not at hz
  obtain ⟨i,j,hij⟩ := hz
  refine ⟨fun k => A k j,fun x => ?_⟩
  rw [row_hit,Hit,funext_iff]
  simp only [imageVec_apply,Pi.zero_apply]
  refine ⟨fun he => he j,fun he s => ?_⟩
  apply mul_left_cancel₀ hij
  rw [mul_zero]
  calc
    _ = A i s * ∑ k, x k * A k j := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro k _
      linear_combination x k * h i k j s
    _ = 0 := by rw [he,mul_zero]

lemma row_proportion {u v : ι → ℤ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ∀ i, a * u i = b * v i) :
    Same (rowMap u) (rowMap v) := by
  intro x
  rw [row_hit,row_hit]
  have e : a * ∑ i, x i * u i = b * ∑ i, x i * v i := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    linear_combination x i * he i
  simpa [ha,hb] using (show a * ∑ i, x i * u i = 0 ↔ b * ∑ i, x i * v i = 0 by rw [e])

omit [Fintype ι] in
lemma row_integral (P : MvPolynomial ι ℤ) (u : ι → ℤ) :
    matrixMeasure P (rowMap u) = rowMeasure P u := by
  rw [rowMeasure,←one_avg]
  let f (t : U) := Real.log ‖along P u (root t)‖
  have h := (volume_preserving_piUnique (fun _ : Unit => U)).integral_comp' f
  refine Eq.trans ?_ h
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have he : output (rowMap u) x = fun i => root (x ()) ^ u i := by
    funext i
    rw [output_product,Fintype.prod_unique]
    rfl
  change Real.log ‖atTorus P (output (rowMap u) x)‖ = f (x ())
  rw [he]
  rfl

lemma thin_le (h : Thin A) (ha : ¬Apart A B) :
    ∀ x, Hit A x → Hit B x := by
  unfold Apart at ha
  push Not at ha
  obtain ⟨v,hv,hv',hv₀⟩ := ha
  intro x hx
  obtain ⟨a,b,hb,e⟩ := h v x hv hx hv₀
  rw [←hit_smul hb,←e]
  by_cases hz : a = 0
  · rw [hz,zero_smul]; exact hit_zero B
  · exact (hit_smul hz).mpr hv'

lemma three_cases (A : Columns κ (Fin 3)) : Low A ∨ Thin A := by
  by_cases h : Low A
  · exact Or.inl h
  right
  unfold Low at h
  push Not at h
  obtain ⟨i,j,r,s,hm⟩ := h
  have hij : i ≠ j := by rintro rfl;exact hm (mul_comm _ _)
  have cases3 : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ t, t = i ∨ t = j ∨ t = k := by decide
  obtain ⟨k,hk⟩ := cases3 i j hij
  have vanish (z : Vec (Fin 3)) (hz : Hit A z) (hz' : z k = 0) : z = 0 := by
    have hz₁ (u : κ) : z i * A i u + z j * A j u = 0 := by
      have he := congrFun hz u
      rw [imageVec_apply,Pi.zero_apply] at he
      have he' : (∑ t ∈ ({i,j} : Finset (Fin 3)), z t * A t u) = 0 := by
        refine Eq.trans ?_ he
        apply sum_subset (subset_univ _)
        intro t _ ht
        simp only [mem_insert,mem_singleton,not_or] at ht
        rw [((hk t).resolve_left ht.1).resolve_left ht.2,hz',zero_mul]
      rwa [sum_pair hij] at he'
    have hd : A i r * A j s - A i s * A j r ≠ 0 := sub_ne_zero.mpr hm
    have hi : z i = 0 := by
      apply mul_left_cancel₀ hd
      linear_combination A j s * hz₁ r - A j r * hz₁ s
    have hj : z j = 0 := by
      apply mul_left_cancel₀ hd
      linear_combination A i r * hz₁ s - A i s * hz₁ r
    funext t
    rcases hk t with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact hz'
  intro x y hx hy hne
  have h₀ : x k ≠ 0 := fun he => hne (vanish _ hx he)
  refine ⟨y k,x k,h₀,sub_eq_zero.mp (vanish _ ?_ ?_)⟩
  · apply hit_sub _ ((hit_smul h₀).mpr hy)
    by_cases hy' : y k = 0
    · rw [hy',zero_smul]; exact hit_zero A
    · exact (hit_smul hy').mpr hx
  · change y k * x k - x k * y k = 0
    ring

namespace Data

variable (r : Data ι) [Fintype κ] [Fintype ρ]

theorem low (ha : Low A) (hb : Low B) (h : matrixMeasure r.P A = matrixMeasure r.P B) :
    Same A B := by
  obtain ⟨u,hu⟩ := low_row ha
  obtain ⟨v,hv⟩ := low_row hb
  rw [r.same hu,r.same hv,row_integral,row_integral] at h
  obtain ⟨a,b,ha',hb',he⟩ := r.read u v h
  exact fun x => (hu x).trans ((row_proportion ha' hb' he x).trans (hv x).symm)

theorem thin (ha : Thin A) (h : matrixMeasure r.P A = matrixMeasure r.P B) :
    Same A B := by
  by_cases he : Apart A B
  · exact r.disjoint he h
  by_contra hne
  exact (r.decreasing (thin_le ha he) hne).ne h.symm

theorem distinct (ha : Low A ∨ Thin A) (hb : Low B ∨ Thin B) :
    matrixMeasure r.P A = matrixMeasure r.P B ↔ Same A B := by
  refine ⟨fun h => ?_,r.same⟩
  rcases ha with ha|ha
  · rcases hb with hb|hb
    · exact r.low ha hb h
    · exact fun x => (r.thin hb h.symm x).symm
  · exact r.thin ha h

end Data
end Smyth.Spec
