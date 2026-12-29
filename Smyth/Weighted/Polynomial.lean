import Smyth.Weighted.Merge
import Smyth.Weighted.Projection
import Mathlib.Algebra.MvPolynomial.Rename

/-! Multiply the coordinate projections as ordinary integer polynomials. -/
noncomputable section
open Smyth.Many Finset MvPolynomial MeasureTheory
open scoped Classical
namespace Smyth.Spec.Family

variable {ι κ : Type} [Fintype ι] {K W N L : ℕ}

abbrev Keys (ι : Type) := Tag (Coord (ι:=ι))

def factorAt (p : Keys ι) (K N L : ℕ) (j : Finset ι) : MvPolynomial ι ℤ :=
  rename (fun i : Coord j => i.val) (poly (part p j) K (N ^ weight L j))

def blend (p : Keys ι) (K N L : ℕ) : MvPolynomial ι ℤ := ∏ j, factorAt p K N L j

omit [Fintype ι] in
lemma factorAt_eval (p : Keys ι) (K N L : ℕ) (j : Finset ι) (x : ι → ℂ) :
    atTorus (factorAt p K N L j) x =
      atTorus (poly (part p j) K (N ^ weight L j)) (fun i => x i.val) := by
  unfold factorAt atTorus
  rw [eval₂_rename]
  rfl

variable {p : Keys ι}

omit [Fintype ι] in
lemma at_ne (h : ∀ j, Controls (part p j) K W) (hN : 2*W ≤ N) (hL : 0 < L)
    {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) (j : Finset ι) :
    atTorus (factorAt p K N L j) x ≠ 0 := by
  rw [factorAt_eval]
  exact poly_ne (h j) (hN.trans (Nat.le_self_pow (weight_pos hL _).ne' _)) (fun i => hx _)

lemma blend_ne (h : ∀ j, Controls (part p j) K W) (hN : 2*W ≤ N) (hL : 0 < L)
    {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    atTorus (blend p K N L) x ≠ 0 := by
  let e := eval₂Hom (Int.castRingHom ℂ) x
  change e (∏ j, factorAt p K N L j) ≠ 0
  rw [map_prod]
  exact prod_ne_zero_iff.mpr (fun j _ => at_ne h hN hL hx j)

lemma positive_factor (p : Labels ι) (K r : ℕ) :
    factor p K r 0 (fun _ => false) ∣ poly p K r := by
  unfold poly
  apply dvd_trans _ (dvd_prod_of_mem _ (mem_range.mpr (tpos K)))
  exact dvd_prod_of_mem _ (mem_univ (fun _ => false))

lemma blend_full (h : ∀ j, Controls (part p j) K W) (hN : 2*W ≤ N) (hL : 0 < L) :
    Full (blend p K N L) := by
  apply full_of_width
  intro i
  let j := ({i} : Finset ι)
  let r := N ^ weight L j
  let F := factor (part p j) K r 0 (fun _ => false)
  have hd : F ∣ poly (part p j) K r := positive_factor _ _ _
  have hr : rename (fun l : Coord j => l.val) F ∣ blend p K N L := by
    apply dvd_trans _ (dvd_prod_of_mem (factorAt p K N L) (mem_univ j))
    exact map_dvd _ hd
  have he : rename (fun l : Coord j => l.val) F =
      C (↑(r ^ q K 0):ℤ) - C (1:ℤ) * X i := by
    have he' : F = C (↑(r ^ q K 0):ℤ) - ∑ l : Coord j, X l := by
      simp [F,factor,flip,move,amount]
    rw [he',map_sub,rename_C,_root_.map_sum,map_one,one_mul]
    simp only [rename_X]
    rw [←sum_subtype j (p:=(· ∈ j)) (fun _ => Iff.rfl) (fun l => (X l : MvPolynomial ι ℤ))]
    simp [j]
  rw [he] at hr
  obtain ⟨Z,hz⟩ := hr
  have hne : Z ≠ 0 := by
    intro hzero
    have hh := blend_ne h hN hL (x:=fun _ => 1) (fun _ => norm_one)
    rw [hz,hzero,mul_zero,atTorus,eval₂_zero] at hh
    exact hh rfl
  rw [hz]
  have hpos : 0 < N := by have := (h j).1;omega
  unfold r
  exact width_factor _ hne _ (by positivity) one_ne_zero

variable [Fintype κ]
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

lemma blended (h : ∀ j, Controls (part p j) K W) (hN : 2*W ≤ N) (hL : 0 < L)
    (A : Columns κ ι) :
    matrixMeasure (blend p K N L) A = result (sectionMap A) p (weight L) K N := by
  have he (x : κ → U) : Real.log ‖atTorus (blend p K N L) (output A x)‖ =
      ∑ j, Real.log ‖atTorus (poly (part p j) K (N ^ weight L j)) (output (sectionMap A j) x)‖ := by
    let e := eval₂Hom (Int.castRingHom ℂ) (output A x)
    change Real.log ‖e (∏ j, factorAt p K N L j)‖ = _
    have hne (j) (_ : j ∈ univ) : ‖e (factorAt p K N L j)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (at_ne h hN hL (fun _ => root_norm _) j)
    rw [map_prod,norm_prod,Real.log_prod hne]
    exact sum_congr rfl (fun j _ => congrArg (fun z : ℂ => Real.log ‖z‖)
      (factorAt_eval p K N L j (output A x)))
  unfold matrixMeasure
  simp_rw [he]
  unfold result matrixMeasure
  apply integral_finsetSum
  intro j _
  have hN' := hN.trans (Nat.le_self_pow (weight_pos hL j).ne' _)
  simp_rw [log_poly (h j) hN']
  exact integrable_finsetSum _ (fun t ht => integrable_finsetSum _
    (fun σ _ => sample_integrable _ (smooth_bound (h j) hN' (mem_range.mp ht) σ)))

end Smyth.Spec.Family
