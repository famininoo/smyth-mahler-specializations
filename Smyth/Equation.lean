import Smyth.Binary
/-!
# The invariant in terms of integer coefficients alone
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

variable {κ : Type} [Fintype κ]

variable {ι ρ : Type} [Fintype ρ]
variable {A : Columns κ ι} {B : Columns ρ ι}

omit [Fintype κ] [Fintype ρ] in
lemma Equations.zero (h : Equations A B) {i : ι} (hi : A i = 0) : B i = 0 := by
  have he : Rel A i i 1 0 := by intro r; simp [hi]
  funext r
  simpa using (h i i 1 0).mp he r

lemma in_ray {u v : ρ → ℤ} {a b : ℤ} (ha : a ≠ 0)
    (he : ∀ j, b * u j = a * v j) :
    Set.range (pair u v) ⊆ Set.range (ray a b) := by
  rintro _ ⟨x,rfl⟩
  choose y hy using fun j => divide ha (x j)
  refine ⟨linear u y,?_⟩
  have e : x = fun j => a • y j := funext (fun j => (hy j).symm)
  rw [e]
  simp only [pair,linear,ray,Prod.mk.injEq,Finset.smul_sum,smul_smul]
  exact ⟨Finset.sum_congr rfl (fun j _ => by rw [mul_comm]),
    Finset.sum_congr rfl (fun j _ => by rw [he j,mul_comm])⟩

lemma Equations.subset (h : Equations A B) (i j : ι) : views B i j ⊆ views A i j := by
  unfold views
  by_cases hu : A i = 0
  · rw [h.zero hu,hu]
    by_cases hv : A j = 0
    · rw [h.zero hv,hv]
      rintro _ ⟨x,rfl⟩
      exact ⟨0,by simp [pair,linear]⟩
    obtain ⟨r,hr⟩ := some_coord hv
    obtain ⟨s,hs⟩ := h.nonzero hr
    rw [line_on_axis _ r hr,line_on_axis _ s hs]
  obtain ⟨r,hr⟩ := some_coord hu
  by_cases hm : ∀ s, A i r * A j s = A i s * A j r
  · rw [line_of_minor_zero _ _ r hr hm]
    exact in_ray hr ((h i j _ _).mp (by
      intro s
      rw [mul_comm,← hm s]))
  · push Not at hm
    obtain ⟨s,hs⟩ := hm
    rw [plane_of_minor_ne _ _ r s hs]
    exact Set.subset_univ _

theorem equations_iff [Fintype ι] (p : Test ι ↪ Nat.Primes)
    (A : Columns κ ι) (B : Columns ρ ι) :
    matrixMeasure (productPoly p) A = matrixMeasure (productPoly p) B ↔
    Equations A B :=
  ⟨recover_relations p.injective,fun h =>
    eq_of_views p (fun i j => Set.Subset.antisymm (h.symm.subset i j) (h.subset i j))⟩

theorem all_binary_relations (k : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        matrixMeasure P A = matrixMeasure P B ↔
          ∀ i j a b, (∀ t, a * A i t = b * A j t) ↔ (∀ t, a * B i t = b * B j t) :=
  ⟨productPoly (primeList (Fin k)),full_of_width (product_width _),torus_ne _,
    fun _ _ A B => equations_iff _ A B⟩

end Smyth.Many
