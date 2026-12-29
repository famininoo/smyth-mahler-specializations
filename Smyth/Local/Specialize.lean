import Smyth.Local.Roots
import Smyth.Local.Polynomial

/-!
# Uniform control on every one-dimensional specialization

A single monomial clears all negative exponents of a row. Several source
monomials may become the same power, so the coefficient bound uses the sum
of the absolute values of the original coefficients.
-/
noncomputable section
open Polynomial
open scoped Polynomial
namespace Smyth.Many.Local

variable {ι : Type} (P : MvPolynomial ι ℤ) (u : ι → ℤ)

def mass : ℕ := ∑ d ∈ P.support, (P.coeff d).natAbs

def index (d : ι →₀ ℕ) : ℤ := ∑ i ∈ d.support, u i * (d i : ℤ)

def offset : ℕ := ∑ d ∈ P.support, (index u d).natAbs

def shifted : ℤ[X] := ∑ d ∈ P.support,
  monomial ((offset P u:ℤ) + index u d).toNat (P.coeff d)

lemma bound (n : ℕ) : ((shifted P u).coeff n).natAbs ≤ mass P := by
  rw [shifted,finsetSum_coeff]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  rw [coeff_monomial]
  split <;> simp

lemma monomial_eval (d : ι →₀ ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ index u d = ∏ i ∈ d.support, (z ^ u i) ^ d i := by
  classical
  unfold index
  induction d.support using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ hz,ih,zpow_mul,zpow_natCast]

abbrev univRow : ℂ[X] := (shifted P u).map (Int.castRingHom ℂ)

lemma eval_row {z : ℂ} (hz : z ≠ 0) :
    (univRow P u).eval z = z ^ offset P u * along P u z := by
  rw [univRow,eval_map,shifted,eval₂_finsetSum,along,MvPolynomial.eval₂_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h : (index u d).natAbs ≤ offset P u := Finset.single_le_sum
    (f:=fun d => (index u d).natAbs) (fun _ _ => Nat.zero_le _) hd
  rw [eval₂_monomial,← zpow_natCast z ((offset P u:ℤ) + index u d).toNat,
    Int.toNat_of_nonneg (by omega),zpow_add₀ hz,zpow_natCast,monomial_eval u d hz]
  ring

lemma row_norm (z : ℂ) (hz : ‖z‖ = 1) :
    ‖along P u z‖ = ‖(univRow P u).eval z‖ := by
  rw [eval_row P u (nz hz),norm_mul,norm_pow,hz,one_pow,one_mul]

variable (hP : ∀ x : ι → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0)

include hP in
lemma row_good : Good (fun z => (univRow P u).eval z) := by
  intro z hz
  refine ⟨(univRow P u).continuousAt,?_⟩
  change (univRow P u).eval z ≠ 0
  rw [eval_row P u (nz hz)]
  exact mul_ne_zero (pow_ne_zero _ (nz hz))
    (hP (fun i => z ^ u i) (fun _ => by rw [norm_zpow,hz,one_zpow]))

include hP in
theorem harmless {p : ℕ} [Fact p.Prime] (hp : mass P < p) :
    LocalUnit p (Real.exp (rowMeasure P u) : ℂ) := by
  have hn : univRow P u ≠ 0 := by
    intro he
    have hh := (row_good P u hP 1 norm_one).2
    simp [he] at hh
  have hs : shifted P u ≠ 0 := by
    intro he
    apply hn
    rw [univRow,he,Polynomial.map_zero]
  have e : rowMeasure P u = (univRow P u).logMahlerMeasure :=
    avg_congr (g:=fun z => (univRow P u).eval z) (row_norm P u)
  rw [e,logMahlerMeasure_eq_log_MahlerMeasure,Real.exp_log (mahlerMeasure_pos_of_ne_zero hn)]
  exact measure_unit hs (fun n => (bound P u n).trans_lt hp)

include hP in
theorem product_exp [Fintype ι] {c : ℕ} (hc : 3 ≤ c) (p : Test ι → Nat.Primes) :
    Real.exp (rowMeasure (P * auxiliary c p) u) =
      Real.exp (rowMeasure P u) * encoded c p u := by
  let g := fun z => ∏ t, auxDir c p u t z
  have he : rowMeasure (P * auxiliary c p) u = avg (fun z => (univRow P u).eval z * g z) := by
    apply avg_congr
    intro z hz
    change ‖(MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => z^(u i))) (P * _)‖ = _
    rw [map_mul,norm_mul,norm_mul]
    exact congrArg₂ (· * ·) (row_norm P u z hz) (row_aux_norm c p u z hz)
  obtain ⟨hg,ha⟩ := avg_prod Finset.univ _ (good_aux hc p u)
  rw [he,avg_mul (row_good P u hP) hg,ha,Real.exp_add,Real.exp_sum,
    rowMeasure,avg_congr (g:=fun z => (univRow P u).eval z) (row_norm P u)]
  rfl

end Smyth.Many.Local
