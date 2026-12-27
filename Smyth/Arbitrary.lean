import Smyth.Support
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Arbitrary dimension, ranks zero and one

There exists a single full-dimensional polynomial that separates all
primitive, positively oriented integer rows and the zero row. No bound
on the exponents is imposed. The zero row represents evaluation at ones.
-/
noncomputable section
namespace Smyth.Many

open MvPolynomial
variable {ι : Type}

def vector (u : ι →₀ ℕ) : ι → ℝ := fun i => u i

def Full (P : MvPolynomial ι ℤ) : Prop :=
  Submodule.span ℝ {x : ι → ℝ | ∃ v ∈ P.support, ∃ u ∈ P.support,
    x = vector v - vector u} = ⊤

lemma full_of_width [Fintype ι] {P : MvPolynomial ι ℤ} (h : ∀ i, Width P i) :
    Full P := by
  classical
  let S := {x : ι → ℝ | ∃ v ∈ P.support, ∃ u ∈ P.support, x = vector v - vector u}
  let V := Submodule.span ℝ S
  have basis (i : ι) : (fun j => if i = j then (1:ℝ) else 0) ∈ V := by
    obtain ⟨u,hu,v,hv,hlt,he⟩ := h i
    have e : vector v - vector u ∈ V :=
      Submodule.subset_span (s:=S) ⟨v,hv,u,hu,rfl⟩
    have hd : (v i:ℝ) - u i ≠ 0 := sub_ne_zero.mpr
      (ne_of_gt (by exact_mod_cast hlt : (u i:ℝ) < v i))
    have k := V.smul_mem ((v i:ℝ) - u i)⁻¹ e
    convert k using 1
    ext j
    by_cases hij : i = j
    · subst j
      simp [vector,hd]
    · simp [vector,hij,he j (Ne.symm hij)]
  change V = ⊤
  refine eq_top_iff.mpr ?_
  intro x _
  rw [pi_eq_sum_univ x]
  exact Submodule.sum_mem _ (fun i _ => V.smul_mem _ (basis i))

def atTorus (P : MvPolynomial ι ℤ) (x : ι → ℂ) : ℂ :=
  eval₂ (Int.castRingHom ℂ) x P

lemma test_ne (p : Test ι → Nat.Primes) (x : ι → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (t : Test ι) : atTorus (testAt p t) x ≠ 0 := by
  let q := (p t).val
  let i := t.1
  let j := t.2.1
  have hq : q+1 < 2*q := step (p t).property
  by_cases h : t.2.2 = true
  · have hne := nz (hx j)
    have hh : atTorus (testAt p t) x = x j * Smyth.coeff (2*q) q (x i) (x j)⁻¹ := by
      unfold atTorus testAt testPoly
      rw [if_pos h,eval₂_sub,eval₂_mul,eval₂_sub,eval₂_C,eval₂_C,eval₂_X,eval₂_X]
      simp only [Int.coe_castRingHom,Int.cast_natCast,Smyth.coeff]
      change ((↑(2*q):ℂ) - x i) * x j - q = _
      field_simp
      ring
    rw [hh]
    exact mul_ne_zero hne (coeff_ne hq (hx i).le (by simp [hx]))
  · unfold atTorus testAt testPoly
    rw [if_neg h,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_C,eval₂_X,eval₂_X]
    simp only [Int.coe_castRingHom,Int.cast_natCast]
    exact coeff_ne hq (hx i).le (hx j).le

lemma torus_ne [Fintype ι] (p : Test ι → Nat.Primes) (x : ι → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    atTorus (productPoly p) x ≠ 0 := by
  let e := eval₂Hom (Int.castRingHom ℂ) x
  change e (∏ t, testAt p t) ≠ 0
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun t _ => test_ne p x hx t)

/-- A single ordinary integer polynomial with a full-dimensional exponent
polytope separates all rank-zero and rank-one normal forms for any k. -/
theorem all_primitive_rows (k : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      Set.InjOn (rowMeasure P) {u | Normal u} :=
  ⟨productPoly (primeList (Fin k)),full_of_width (product_width _),torus_ne _,rank_one _⟩

end Smyth.Many
