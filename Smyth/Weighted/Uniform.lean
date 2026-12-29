import Smyth.Weighted.Span

/-!
The same polynomial separates every pair in a family of forms whose
relation lattices have bounded shape, across all row counts. It also
separates all pairs having a bounded spanning set of common relations.
-/
noncomputable section
open Smyth.Many Finset
namespace Smyth.Spec.Family

variable {ι κ ρ : Type} [Fintype ι]
  {A : Columns κ ι} {B : Columns ρ ι} {d R : ℕ}

/-- After clearing a denominator, x is an integer combination of vectors
satisfying H and of length at most R. -/
def Generated (H : Vec ι → Prop) (R : ℕ) (x : Vec ι) : Prop :=
  ∃ (a : ℤ) (s : Finset (Vec ι)) (c : Vec ι → ℤ), a ≠ 0 ∧
    (∀ y ∈ s, H y ∧ len y ≤ R) ∧ a • x = ∑ y ∈ s, c y • y

/-- A bound for the ratio of the last and first successive minima
with respect to the unit ball of the 1-norm. -/
def ShapeBound (A : Columns κ ι) (R : ℕ) : Prop :=
  ∀ u, Hit A u → u ≠ 0 → ∀ x, Hit A x → Generated (Hit A) (R * len u) x

def JointBound (A : Columns κ ι) (B : Columns ρ ι) (R : ℕ) : Prop :=
  ∀ x, Hit A x → Hit B x → Generated (fun y => Hit A y ∧ Hit B y) R x

lemma Generated.detect {H : Vec ι → Prop} {x : Vec ι} (h : Generated H R x)
    (f : Vec ι →+ ℤ) (hf : f x ≠ 0) :
    ∃ y, H y ∧ len y ≤ R ∧ f y ≠ 0 := by
  obtain ⟨a,s,c,ha,hs,he⟩ := h
  by_contra! hne
  have hh := congrArg f he
  rw [map_zsmul,map_sum] at hh
  have hz : ∑ y ∈ s, f (c y • y) = 0 := by
    apply sum_eq_zero
    intro y hy
    rw [map_zsmul,hne y (hs y hy).1 (hs y hy).2,smul_zero]
  exact mul_ne_zero ha hf (hh.trans hz)

lemma joint_span (h : JointBound A B R) (d : ℕ) : SpanGap A B R d := by
  intro x f ha hb _ hf
  obtain ⟨y,⟨hy,hy'⟩,hl,he⟩ := (h x ha hb).detect f hf
  exact ⟨y,hy,hy',hl,he⟩

def rowFun (A : Columns κ ι) (r : κ) : Vec ι →+ ℤ where
  toFun := fun x => imageVec A x r
  map_zero' := congrFun (hit_zero A) _
  map_add' := by
    intro x y
    simp [imageVec_apply,add_mul,sum_add_distrib]

lemma shape_one (h : ShapeBound A R) {x : Vec ι} (ha : Hit A x) (hb : ¬Hit B x)
    (hi : Initial A B d) {u : Vec ι} (hu : Hit A u) (hne : u ≠ 0) : d ≤ R * len u := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (show imageVec B x ≠ 0 from hb)
  obtain ⟨y,hy,hl,he⟩ := (h u hu hne x ha).detect (rowFun B r) hr
  exact (hi y (fun heq => he (congrFun (heq.mp hy) r))).trans hl

lemma shape_shared (ha : ShapeBound A R) (hb : ShapeBound B R) (hd : First A B d) :
    Shared A B R d := by
  intro u hu hu' hn
  obtain ⟨⟨x,hx,_⟩,hi⟩ := hd
  by_cases he : Hit A x
  · exact shape_one ha he (fun h => hx (iff_of_true he h)) hi hu hn
  · have ht : Hit B x := by by_contra h;exact hx (iff_of_false he h)
    exact shape_one hb ht he (fun v h => hi v (fun e => h e.symm)) hu' hn

lemma shared_span (h : Shared A B R d) : SpanGap A B R d := by
  intro x f ha hb hl hf
  have hx : x ≠ 0 := fun he => hf (by rw [he,map_zero])
  exact (hl.not_ge (h x ha hb hx)).elim

theorem bounded_shapes (k R : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        SHNF A → SHNF B →
          ((ShapeBound A R ∧ ShapeBound B R) ∨ JointBound A B R ∨
            (∀ d, First A B d → SpanGap A B R d)) →
          matrixMeasure P A = matrixMeasure P B → r = s ∧ HEq A B := by
  obtain ⟨P,α,hP,ht',ha,_,hh⟩ := all_spans k R
  refine ⟨P,hP,ht',fun r s A B hA hB hc he => hA.unique hB ?_⟩
  change Same A B
  by_contra hne
  obtain ⟨d,_,hi,x,hx,hl⟩ := smallest_change hne
  have hd : First A B d := ⟨⟨x,(mem_changes.mp hx).2,hl⟩,hi⟩
  have h : SpanGap A B R d := by
    rcases hc with ⟨hu,hv⟩|hj|h
    · exact shared_span (shape_shared hu hv hd)
    · exact joint_span hj d
    · exact h d hd
  have hlt := hh r s A B d hd h
  rw [he,sub_self,abs_zero] at hlt
  exact hlt.not_ge (pow_nonneg ha.le _)

end Smyth.Spec.Family
