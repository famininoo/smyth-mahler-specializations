import Smyth.Weighted.Result

/-!
Common relations which are much shorter than the first difference can
be handled together if they all lie in the rational span of bounded ones.
We express span membership by testing all integral linear functionals.
-/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec.Family

variable {ι κ ρ : Type} [Fintype ι]
  {A : Columns κ ι} {B : Columns ρ ι} {d R : ℕ}

def SpanGap (A : Columns κ ι) (B : Columns ρ ι) (R d : ℕ) :=
  ∀ (x : Vec ι) (f : Vec ι →+ ℤ), Hit A x → Hit B x → R * len x < d → f x ≠ 0 →
    ∃ y, Hit A y ∧ Hit B y ∧ len y ≤ R ∧ f y ≠ 0

def ht (R : ℕ) : ℕ → ℕ
  | 0 => R+1
  | t+1 => 2 * ht R t * ht R t

lemma ht_pos (R t : ℕ) : 0 < ht R t := by
  induction t with
  | zero => rw [ht];omega
  | succ t ih => rw [ht];positivity

lemma ht_mono (R : ℕ) : Monotone (ht R) := by
  apply monotone_nat_of_le_succ
  intro t
  have hh := ht_pos R t
  rw [ht]
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma ht_ge (R t : ℕ) : R ≤ ht R t :=
  (show R ≤ ht R 0 by rw [ht];omega).trans (ht_mono R (Nat.zero_le _))

def coord (i : ι) : Vec ι →+ ℤ where
  toFun := fun x => x i
  map_zero' := rfl
  map_add' := by intros;rfl

lemma span_step (h : SpanGap A B R d) (S : Finset ι)
    {x : Vec ι} (hx : Hit A x) (hx' : Hit B x) (hd : R * len x < d)
    (hz : ∀ j ∈ S, x j = 0) (f : Vec ι →+ ℤ) (hf : f x ≠ 0) :
    ∃ y, Hit A y ∧ Hit B y ∧ len y ≤ ht R S.card ∧ f y ≠ 0 ∧ ∀ j ∈ S, y j = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨y,hy,hy',hl,he⟩ := h x f hx hx' hd hf
    exact ⟨y,hy,hy',hl.trans (ht_ge _ _),he,by simp⟩
  | insert i S hi ih =>
    have hz' : ∀ j ∈ S, x j = 0 := fun j hj => hz _ (mem_insert_of_mem hj)
    obtain ⟨y,hy,hy',hl,he,hw⟩ := ih hz' f hf
    rw [card_insert_of_notMem hi]
    by_cases h₀ : y i = 0
    · exact ⟨y,hy,hy',hl.trans (ht_mono R (Nat.le_succ _)),he,by simpa [h₀] using hw⟩
    let g := y i • f - f y • coord i
    have hxi := hz i (mem_insert_self _ _)
    have hg : g x ≠ 0 := by
      change y i * f x - f y * x i ≠ 0
      rw [hxi,mul_zero,sub_zero]
      exact mul_ne_zero h₀ hf
    obtain ⟨z,hz₁,hz₂,hz₃,hz₄,hz₅⟩ := ih hz' g hg
    refine ⟨eliminate z y i,(eliminate_hit hy h₀).mpr hz₁,(eliminate_hit hy' h₀).mpr hz₂,
      ?_,?_,?_⟩
    · rw [ht]
      exact (eliminate_length _ _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hz₃)
    · unfold eliminate
      rw [map_sub,map_zsmul,map_zsmul]
      change y i * f z - z i * f y ≠ 0
      rw [mul_comm (z i)]
      exact hz₄
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · change y j * z j - z j * y j = 0
        ring
      · simp [eliminate,hz₅ j hj,hw j hj]

theorem allow_span (h : SpanGap A B R d) : Allowed A B (ht R (Fintype.card ι)) d := by
  intro j
  by_cases hs : Shared (sectionMap A j) (sectionMap B j) R d
  · exact Or.inr (fun x ha hb hx => (hs x ha hb hx).trans
      (Nat.mul_le_mul_right _ (ht_ge _ _)))
  unfold Shared at hs
  push Not at hs
  obtain ⟨z,hz,hz',hne,hl⟩ := hs
  obtain ⟨i,hi⟩ := some_coord hne
  let v := extend j z
  have hv : Hit A v := (hit_extend _ _ _).mpr hz
  have hv' : Hit B v := (hit_extend _ _ _).mpr hz'
  have hd : R * len v < d := by simpa [v] using hl
  have he : coord i.val v ≠ 0 := by
    change extend j z i.val ≠ 0
    simpa [extend,i.property] using hi
  obtain ⟨y,hy,hy',h₀,h₁,h₂⟩ := span_step h jᶜ hv hv' hd
    (fun t ht => within j z t (mem_compl.mp ht)) (coord i.val) he
  have hw : Within j y := fun t ht => h₂ t (mem_compl.mpr ht)
  left
  refine ⟨shrink j y,?_,?_,?_,?_⟩
  · rw [Hit,image_shrink _ hw]
    exact hy
  · rw [Hit,image_shrink _ hw]
    exact hy'
  · intro hy₀
    exact h₁ (congrFun hy₀ i)
  · rw [len_shrink hw]
    exact h₀.trans (ht_mono _ (card_le_univ _))

theorem all_spans (k R : ℕ) :
    ∃ (P : MvPolynomial (Fin k) ℤ) (α : ℝ), Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      0 < α ∧ α < 1 ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k))
        (d : ℕ), First A B d → SpanGap A B R d →
          α ^ d < |matrixMeasure P A - matrixMeasure P B| := by
  obtain ⟨P,α,hP,ht',ha,hb,hh⟩ := weighted k (ht R (Fintype.card (Fin k))) (ht_pos _ _)
  exact ⟨P,α,hP,ht',ha,hb,fun r s A B d hd h => hh r s A B d hd (allow_span h)⟩

end Smyth.Spec.Family
