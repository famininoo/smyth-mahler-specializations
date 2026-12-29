import Smyth.Charts.Multiple

/-!
Agreement through support size d implies that two different sections on
d+1 coordinates have trivial intersection. This is a statement about
arbitrary integer matrices, without a rank restriction.
-/
noncomputable section
open Smyth.Many Smyth.Spec.Family Finset
open scoped Classical
namespace Smyth.Spec.Levels
variable {ι κ ρ : Type} [Fintype ι] {A : Columns κ ι} {B : Columns ρ ι}
  {d : ℕ}

def Agree (A : Columns κ ι) (B : Columns ρ ι) (d : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ d → ∀ x, Within S x → (Hit A x ↔ Hit B x)

lemma agree_iff : Agree A B d ↔
    ∀ S : Finset ι, S.card ≤ d → Same (sectionMap A S) (sectionMap B S) := by
  constructor
  · intro h S hs x
    have he := h S hs _ (within S x)
    rwa [hit_extend,hit_extend] at he
  · intro h S hs x hx
    have he := h S hs (shrink S x)
    simpa only [Hit,image_shrink _ hx] using he

lemma agree_all (h : Agree A B (Fintype.card ι)) : Same A B :=
  fun x => h univ (by simp) x (by simp [Within])

lemma disjoint_or_same (h : Agree A B d) {S : Finset ι} (hs : S.card ≤ d+1) :
    Same (sectionMap A S) (sectionMap B S) ∨ Apart (sectionMap A S) (sectionMap B S) := by
  by_cases he : Apart (sectionMap A S) (sectionMap B S)
  · exact Or.inr he
  unfold Apart at he
  push Not at he
  obtain ⟨u,hu,hu',hne⟩ := he
  let y := extend S u
  have hy : Hit A y := (hit_extend _ _ _).mpr hu
  have hy' : Hit B y := (hit_extend _ _ _).mpr hu'
  obtain ⟨i,hi⟩ := some_coord (show y ≠ 0 from
    fun e => hne (extend_inj S (e.trans (extend_zero S).symm)))
  have hmem : i ∈ S := by
    by_contra hn
    exact hi (within S u i hn)
  left
  intro v
  let x := extend S v
  have hw : Within (S.erase i) (eliminate x y i) := by
    intro j hj
    by_cases hji : j = i
    · subst j
      change y i * x i - x i * y i = 0
      ring
    · have hn : j ∉ S := fun h => hj (mem_erase.mpr ⟨hji,h⟩)
      have hx₀ : x j = 0 := within S v j hn
      have hy₀ : y j = 0 := within S u j hn
      simp [eliminate,hx₀,hy₀]
  have eq := h (S.erase i) (by rw [card_erase_of_mem hmem];omega) _ hw
  rw [eliminate_hit hy hi,eliminate_hit hy' hi] at eq
  exact (hit_extend A S v).symm.trans (eq.trans (hit_extend B S v))

lemma eq_two (h : Equations A B) : Agree A B 2 := by
  intro S hs x hx
  have hv (M : Columns κ ι) : imageVec M x = ∑ i ∈ S, x i • M i :=
    (sum_subset (subset_univ _) (fun j _ hj => by rw [hx _ hj,zero_smul])).symm
  have hw (M : Columns ρ ι) : imageVec M x = ∑ i ∈ S, x i • M i :=
    (sum_subset (subset_univ _) (fun j _ hj => by rw [hx _ hj,zero_smul])).symm
  rw [Hit,Hit,hv,hw,funext_iff,funext_iff]
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h₀|h₁|h₂
  · simp [card_eq_zero.mp h₀]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h₁
    simpa [Smyth.Many.Rel] using (h i i (x i) 0)
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h₂
    simp only [sum_pair hij,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have he := h i j (x i) (-(x j))
    simpa only [Smyth.Many.Rel,neg_mul,← add_eq_zero_iff_eq_neg] using he

end Smyth.Spec.Levels
