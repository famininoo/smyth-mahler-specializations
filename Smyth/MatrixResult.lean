import Smyth.MatrixIntegral
/-!
# A single Mahler measure determines all two-coordinate images

Matrices on the two sides can have different numbers of rows.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

variable {κ : Type} [Fintype κ]

variable {ι : Type} [Fintype ι] {ρ : Type} [Fintype ρ]

def views (A : Columns κ ι) (i j : ι) : Set Plane := Set.range (pair (A i) (A j))

def Displays (A : Columns κ ι) (D : ι → ι → Shape) : Prop :=
  ∀ i j, Shows (A i) (A j) (D i j)

def readBit (D : ι → ι → Shape) (t : Test ι) := (D t.1 t.2.1).bit t.2.2

omit [Fintype ι] in
lemma displays (A : Columns κ ι) : ∃ D, Displays A D := by
  choose D hD using fun i j => choose_shape (A i) (A j)
  exact ⟨D,hD⟩

theorem matrix_rate {p : Test ι → Nat.Primes} (hp : Function.Injective p)
    {A : Columns κ ι} {D : ι → ι → Shape} (hd : Displays A D) (t : Test ι) :
    ∃ n : ℕ, Rate (p t).val (Real.exp (matrixMeasure (productPoly p) A))
      (n + readBit D t) := by
  classical
  have : Fact (p t).val.Prime := ⟨(p t).property⟩
  have h (s : Test ι) : ∃ r : ℕ, Rate (p t).val (Real.exp (pairTerm p A s))
      (r + if (p s).val = (p t).val then readBit D s else 0) :=
    projected_rate (p s).property (p t).property s.2.2 (hd s.1 s.2.1)
  choose n hn using h
  have hr := rate_prod Finset.univ _ _ hn
  have e (i : Test ι) : (p i).val = (p t).val ↔ i = t :=
    ⟨fun he => hp (Subtype.ext he),fun he => by rw [he]⟩
  refine ⟨∑ i, n i,?_⟩
  rw [matrix_sum, Real.exp_sum]
  simpa only [Finset.sum_add_distrib,e,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Nat.cast_sum] using hr

theorem recover_views {p : Test ι → Nat.Primes} (hp : Function.Injective p)
    {A : Columns κ ι} {B : Columns ρ ι}
    (h : matrixMeasure (productPoly p) A = matrixMeasure (productPoly p) B) :
    ∀ i j, views A i j = views B i j := by
  obtain ⟨D,hd⟩ := displays A
  obtain ⟨E,he⟩ := displays B
  have hb (i j : ι) (e : Bool) : (D i j).bit e = (E i j).bit e := by
    let t := (i,j,e)
    obtain ⟨m,hm⟩ := matrix_rate hp hd t
    obtain ⟨n,hn⟩ := matrix_rate hp he t
    rw [h] at hm
    have : Fact (p t).val.Prime := ⟨(p t).property⟩
    exact (split_rate ((D i j).bounds e) ((E i j).bounds e) (hm.unique hn)).2
  have hz (i) : A i = 0 ↔ B i = 0 := by
    rw [(hd i i).self rfl,(he i i).self rfl,hb]
  intro i j
  have hx := (hd i j).x.symm.trans ((hz i).trans (he i j).x)
  have hy := (hd i j).y.symm.trans ((hz j).trans (he i j).y)
  exact (hd i j).image.trans ((Shape.same hx hy (hb i j)).trans (he i j).image.symm)

lemma eq_of_views (p : Test ι → Nat.Primes)
    {A : Columns κ ι} {B : Columns ρ ι}
    (h : ∀ i j, views A i j = views B i j) :
    matrixMeasure (productPoly p) A = matrixMeasure (productPoly p) B := by
  rw [matrix_sum,matrix_sum]
  exact Finset.sum_congr rfl (fun t _ => same_pairLog (p t).property t.2.2 (h t.1 t.2.1))

theorem views_iff (p : Test ι ↪ Nat.Primes) (A : Columns κ ι) (B : Columns ρ ι) :
    matrixMeasure (productPoly p) A = matrixMeasure (productPoly p) B ↔
    ∀ i j, views A i j = views B i j :=
  ⟨recover_views p.injective,eq_of_views p⟩

/-- The same full-dimensional polynomial works simultaneously for every
pair of row counts, including zero. -/
theorem all_two_coordinate_images (k : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        matrixMeasure P A = matrixMeasure P B ↔ ∀ i j, views A i j = views B i j :=
  ⟨productPoly (primeList (Fin k)),full_of_width (product_width _),torus_ne _,
    fun _ _ A B => views_iff _ A B⟩

end Smyth.Many
