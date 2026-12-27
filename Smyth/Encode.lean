import Smyth.Marker
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Fintype.EquivFin

/-!
# Encoding integer rows by an ordinary multivariable polynomial
-/
noncomputable section
namespace Smyth
namespace Many


open MvPolynomial
variable {ι : Type} {α : Type}

def testPoly (q : ℕ) (i j : ι) (b : Bool) : MvPolynomial ι ℤ :=
  if b then (C (↑(2*q):ℤ) - X i) * X j - C (q:ℤ)
  else C (↑(2*q):ℤ) - (X i + C (q:ℤ) * X j)

def testAt (p : Test ι → Nat.Primes) (t : Test ι) : MvPolynomial ι ℤ :=
  testPoly (p t).val t.1 t.2.1 t.2.2

def along (P : MvPolynomial ι ℤ) (u : ι → ℤ) (z : ℂ) : ℂ :=
  eval₂ (Int.castRingHom ℂ) (fun i => z^(u i)) P

lemma norm_test (q : ℕ) (i j : ι) (b : Bool) (u : ι → ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖along (testPoly q i j b) u z‖ =
      ‖dir (2*q) q (u i) (if b then -u j else u j) z‖ := by
  cases b with
  | false => simp [along,testPoly,dir,coeff]
  | true =>
    have hn : z^(u j) ≠ 0 := zpow_ne_zero _ (nz hz)
    have e : along (testPoly q i j true) u z =
        z^(u j) * dir (2*q) q (u i) (-u j) z := by
      simp only [along,testPoly,if_true,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,dir,coeff,
        zpow_neg,Int.coe_castRingHom, Int.cast_natCast]
      field_simp
      ring
    rw [e,norm_mul,norm_zpow,hz,one_zpow,one_mul,if_pos rfl]

lemma avg_prod (s : Finset α) (f : α → ℂ → ℂ) (h : ∀ i, Good (f i)) :
    Good (fun z => ∏ i ∈ s, f i z) ∧
      avg (fun z => ∏ i ∈ s, f i z) = ∑ i ∈ s, avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact ⟨fun _ _ => ⟨continuousAt_const,one_ne_zero⟩,by
      simp [avg,Real.circleAverage_const]⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact ⟨(h i).mul ih.1,(avg_mul (h i) ih.1).trans (congrArg (avg (f i) + ·) ih.2)⟩

variable [Fintype ι]

def productPoly (p : Test ι → Nat.Primes) : MvPolynomial ι ℤ := ∏ t, testAt p t

def rowMeasure (P : MvPolynomial ι ℤ) (u : ι → ℤ) := avg (along P u)

def funAt (p : Test ι → Nat.Primes) (u : ι → ℤ) (t : Test ι) :=
  dir (2 * (p t).val) (p t).val (first u t) (second u t)

lemma rowProduct (p : Test ι → Nat.Primes) (u : ι → ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖along (productPoly p) u z‖ = ‖∏ t, funAt p u t z‖ := by
  let e := eval₂Hom (Int.castRingHom ℂ) (fun i => z^(u i))
  change ‖e (∏ t, testAt p t)‖ = _
  rw [map_prod,norm_prod,norm_prod]
  exact Finset.prod_congr rfl (fun t _ => norm_test _ _ _ _ u hz)

omit [Fintype ι] in
lemma good_data (p : Test ι → Nat.Primes) (u : ι → ℤ) (t : Test ι) : Good (funAt p u t) :=
  good_dir (step (p t).property) _ _

lemma row_value (p : Test ι → Nat.Primes) (u : ι → ℤ) :
    Real.exp (rowMeasure (productPoly p) u) = encoded p u := by
  unfold rowMeasure
  rw [avg_congr (g:=fun z => ∏ t, funAt p u t z) (rowProduct p u),
    (avg_prod Finset.univ _ (good_data p u)).2,Real.exp_sum]
  rfl

lemma row_ne_zero (p : Test ι → Nat.Primes) (u : ι → ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    along (productPoly p) u z ≠ 0 := by
  rw [← norm_ne_zero_iff, rowProduct p u z hz]
  exact norm_ne_zero_iff.mpr (((avg_prod Finset.univ _ (good_data p u)).1 z hz).2)

lemma product_ne (p : Test ι → Nat.Primes) : productPoly p ≠ 0 := by
  intro h
  have e := row_ne_zero p (fun _ => 0) (norm_one (α:=ℂ))
  rw [h,along,eval₂_zero] at e
  exact e rfl

def primeList (ι : Type) [Fintype ι] : Test ι ↪ Nat.Primes :=
  (Fintype.equivFin (Test ι)).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding Nat.Primes))

theorem rank_one [LinearOrder ι] (p : Test ι ↪ Nat.Primes) :
    Set.InjOn (rowMeasure (productPoly p)) {u | Normal u} := by
  intro u hu v hv e
  apply separate_rows p.injective hu hv
  rw [← row_value,← row_value,e]

end Many
end Smyth
