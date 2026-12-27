import Smyth.Equation
import Mathlib.Order.Preorder.Finite

/-!
# Separating all disjoint-support saturated Hermite forms

Here every row is primitive with a positive pivot and the pivots are
strictly increasing. Disjoint row supports force all entries above the
pivots to vanish. They also guarantee that adding multiples of later
rows preserves primitivity.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many


variable {ι : Type} [Fintype ι] [LinearOrder ι] {r s : ℕ}

def Pivot (A : Columns (Fin r) ι) (a : Fin r → ι) :=
  StrictMono a ∧ ∀ i, 0 < A (a i) i ∧ ∀ j, j < a i → A j i = 0

def DisjointForm (A : Columns (Fin r) ι) : Prop :=
  separateSupport A ∧ (∀ i, content (row A i) = 1) ∧ ∃ a, Pivot A a

variable {A : Columns (Fin r) ι} {B : Columns (Fin s) ι}

omit [Fintype ι] in
lemma compare_pivots (h : Equations A B) (hs : separateSupport A) (ht : separateSupport B)
    {a : Fin r → ι} {b : Fin s → ι} (ha : Pivot A a) (hb : Pivot B b)
    (i : Fin r) (j : Fin s) (he : B (a i) j ≠ 0) : a i = b j := by
  rcases lt_trichotomy (a i) (b j) with hl|eq|hg
  · exact (he ((hb.2 j).2 _ hl)).elim
  · exact eq
  · have e := match_rows h hs ht (ha.2 i).1.ne' he (b j)
    rw [(ha.2 i).2 _ hg,mul_zero] at e
    exact (mul_ne_zero (ha.2 i).1.ne' (hb.2 j).1.ne' e).elim

theorem increasing_match (h : Equations A B)
    (hu : DisjointForm A) (hv : DisjointForm B) :
    ∃ f : Fin r → Fin s, StrictMono f ∧ ∀ i, row A i = row B (f i) := by
  obtain ⟨hs,hu,a,ha⟩ := hu
  obtain ⟨ht,hv,b,hb⟩ := hv
  choose f hf using fun i => h.nonzero (ha.2 i).1.ne'
  have ef (i) : a i = b (f i) := compare_pivots h hs ht ha hb i (f i) (hf i)
  refine ⟨f,fun i j e => hb.1.lt_iff_lt.mp (by rw [← ef,← ef];exact ha.1 e),?_⟩
  intro i
  have ha0 : 0 < A (a i) i := (ha.2 i).1
  have hb0 : 0 < B (a i) (f i) := by rw [ef]; exact (hb.2 _).1
  have main := match_rows h hs ht ha0.ne' hb0.ne'
  have hd1 := dvd_from_cross (u:=row A i) (v:=row B (f i)) (i:=a i)
    ((primitive_iff _).mpr (hu i)) main
  have hd2 := dvd_from_cross (u:=row B (f i)) (v:=row A i) (i:=a i)
    ((primitive_iff _).mpr (hv (f i))) (fun k => (main k).symm)
  have h₀ : A (a i) i = B (a i) (f i) := by
    have eq := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hd1)
      (Int.natAbs_dvd_natAbs.mpr hd2)
    unfold row at eq
    omega
  ext j
  change A j i = B j (f i)
  apply mul_left_cancel₀ ha0.ne'
  exact ((main j).trans (by rw [h₀])).symm

theorem identify (hu : DisjointForm A) (hv : DisjointForm B) (h : Equations A B) :
    r = s ∧ HEq A B := by
  obtain ⟨f,hf,hrow⟩ := increasing_match h hu hv
  obtain ⟨g,hg,_⟩ := increasing_match h.symm hv hu
  have h1 : r ≤ s := by simpa using Fintype.card_le_of_injective _ hf.injective
  have h2 : s ≤ r := by simpa using Fintype.card_le_of_injective _ hg.injective
  have e := le_antisymm h1 h2
  subst s
  rw [hf.eq_id] at hrow
  refine ⟨rfl,heq_of_eq ?_⟩
  funext j i
  exact congrFun (hrow i) j

theorem all_disjoint_forms (k : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        DisjointForm A → DisjointForm B → matrixMeasure P A = matrixMeasure P B →
          r = s ∧ HEq A B :=
  ⟨productPoly (primeList (Fin k)),full_of_width (product_width _),torus_ne _,
    fun _ _ _ _ hu hv he => identify hu hv (recover_relations (primeList _).injective he)⟩

end Smyth.Many
