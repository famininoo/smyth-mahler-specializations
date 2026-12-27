import Smyth.PairMean
import Smyth.Arbitrary

/-!
# The Mahler integral for an arbitrary monomial substitution

The columns of a matrix are its exponent vectors.  Each input coordinate is
a phase in ℝ/ℤ and the measure is Haar probability measure on the product.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

variable {κ : Type} [Fintype κ]


local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩
variable {ι : Type}

abbrev Columns (κ ι : Type) := ι → κ → ℤ

def output (A : Columns κ ι) (x : κ → U) (i : ι) : ℂ :=
  root (linear (A i) x)

lemma output_product (A : Columns κ ι) (x : κ → U) (i : ι) :
    output A x i = ∏ j, (root (x j))^(A i j) := by
  unfold output linear
  have e (s : Finset κ) : root (∑ j ∈ s, A i j • x j) = ∏ j ∈ s, (root (x j))^(A i j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [root]
    | insert j s hj ih =>
      have h (a b : U) : root (a+b) = root a * root b := by
        simp [root,AddCircle.toCircle_add]
      rw [Finset.sum_insert hj,Finset.prod_insert hj,h,root_mul,ih]
  exact e _

def matrixMeasure (P : MvPolynomial ι ℤ) (A : Columns κ ι) : ℝ :=
  ∫ x, Real.log ‖atTorus P (output A x)‖

def pairTerm (p : Test ι → Nat.Primes) (A : Columns κ ι) (t : Test ι) : ℝ :=
  pairLog (p t).val t.2.2 (A t.1) (A t.2.1)

def samplePair (p : Test ι → Nat.Primes) (A : Columns κ ι) (t : Test ι) (x : κ → U) : ℝ :=
  integrand (p t).val t.2.2 (pair (A t.1) (A t.2.1) x)

lemma samplePair_eq (p : Test ι → Nat.Primes) (A : Columns κ ι) (t : Test ι) (x : κ → U) :
    Real.log ‖atTorus (testAt p t) (output A x)‖ = samplePair p A t x := by
  let z := output A x
  let i := t.1
  let j := t.2.1
  let q := (p t).val
  change Real.log ‖atTorus (testAt p t) z‖ =
    Real.log ‖Smyth.coeff (2*q) q (z i) (twist t.2.2 (z j))‖
  have hz : ‖z j‖ = 1 := root_norm _
  have hn := nz hz
  by_cases h : t.2.2 = true
  · have e : atTorus (testAt p t) z = z j * Smyth.coeff (2*q) q (z i) (z j)⁻¹ := by
      simp only [atTorus,testAt,testPoly,if_pos h,MvPolynomial.eval₂_sub,
        MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,MvPolynomial.eval₂_X,Int.coe_castRingHom,
        Int.cast_natCast,Smyth.coeff]
      change ((↑(2*q):ℂ)-z i)*z j-q = _
      field_simp
      ring
    rw [e,norm_mul,hz,one_mul,twist,if_pos h]
  · simp only [atTorus,testAt,testPoly,if_neg h,MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,MvPolynomial.eval₂_X,
      Int.coe_castRingHom,Int.cast_natCast,Smyth.coeff,twist]
    rfl

variable [Fintype ι]

lemma sample_sum (p : Test ι → Nat.Primes) (A : Columns κ ι) (x : κ → U) :
    Real.log ‖atTorus (productPoly p) (output A x)‖ =
      ∑ t, samplePair p A t x := by
  let e := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (output A x)
  change Real.log ‖e (∏ t, testAt p t)‖ = _
  have hn (t) (_ : t ∈ Finset.univ) : ‖e (testAt p t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (test_ne p (output A x) (fun _ => root_norm _) t)
  rw [map_prod,norm_prod,Real.log_prod hn]
  exact Finset.sum_congr rfl (fun t _ => samplePair_eq p A t x)

lemma matrix_sum (p : Test ι → Nat.Primes) (A : Columns κ ι) :
    matrixMeasure (productPoly p) A = ∑ t, pairTerm p A t := by
  unfold matrixMeasure
  simp_rw [sample_sum]
  apply integral_finsetSum
  intro t _
  have hc : Continuous (samplePair p A t) :=
    (cont_integrand (p t).property _).comp (cont_pair _ _)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Smyth.Many
