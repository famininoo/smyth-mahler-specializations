import Smyth.Length.Chain

/-!
# Reducing an arbitrary coefficient budget to finitely many affine forms

We index an affine form by one coefficient for the constant and one per
variable. For the upper bound we retain all signs. The highest layer
will only require the form with all coefficients one.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def weight (a : Fin k → ℤ) : ℕ := ∑ i, (a i).natAbs

def budget (B : ℕ) : Set ℝ :=
  {x | ∃ (k : ℕ) (P : Poly k), Local.mass P ≤ B ∧ x ∈ genuine P 0}

def affine (a : Fin (k+1) → ℤ) : Poly k :=
  MvPolynomial.C (a 0) + ∑ i : Fin k, MvPolynomial.C (a i.succ) * MvPolynomial.X i

lemma spike {ι : Type} [DecidableEq ι] (S : Finset ι) (z : ι) (a : ℤ) :
    ∑ i ∈ S, (if z = i then a else 0 : ℤ).natAbs ≤ a.natAbs := by
  simp only [apply_ite Int.natAbs,Int.natAbs_zero,sum_ite_eq]
  split <;> simp

lemma mass_le (a : Fin (k+1) → ℤ) : Local.mass (affine a) ≤ weight a := by
  let S := (affine a).support
  let f := fun (i : Fin k) (d : Fin k →₀ ℕ) =>
    if Finsupp.single i 1 = d then a i.succ else (0 : ℤ)
  let g := fun (d : Fin k →₀ ℕ) => if 0 = d then a 0 else (0 : ℤ)
  have hh (d : Fin k →₀ ℕ) : (affine a).coeff d = g d + ∑ i, f i d := by
    simp only [affine,MvPolynomial.coeff_add,MvPolynomial.coeff_sum,MvPolynomial.coeff_C,
      MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X,mul_ite,mul_one,mul_zero,f,g]
  rw [weight,Fin.sum_univ_succ]
  calc
    Local.mass (affine a) ≤ ∑ d ∈ S, ((g d).natAbs + ∑ i, (f i d).natAbs) := by
      apply Finset.sum_le_sum
      intro d _
      rw [hh]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left (Int.natAbs_sum_le _ _) _)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_comm (s:=S) (t:=univ)]
      exact Nat.add_le_add (spike S 0 _) (Finset.sum_le_sum fun i _ =>
        spike S (Finsupp.single i 1) _)

lemma affine_eval (a : Fin (k+1) → ℤ) (B : MatrixAt k r) (x : Torus r) :
    evaluateAt (affine a) B x =
      (a 0:ℂ) + ∑ i : Fin k, (a i.succ:ℂ) * wave (B i) x := by
  let e := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (output B x)
  change e (MvPolynomial.C (a 0) + ∑ i : Fin k, MvPolynomial.C (a i.succ) * MvPolynomial.X i) = _
  rw [_root_.map_add,_root_.map_sum]
  simp only [e,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X,Int.coe_castRingHom,output,wave]

lemma form_affine (n : ℕ) : form n = affine (Fin.cons (n:ℤ) (fun _ => -1)) := by
  simp [form,affine,sub_eq_add_neg]

lemma form_mass (n : ℕ) : Local.mass (form n) ≤ 2*n := by
  rw [form_affine]
  exact (mass_le _).trans (by simp [weight,Fin.sum_univ_succ,two_mul])

lemma cast_sum {P : Poly k} (e : Fin (s+1) ≃ P.support)
    {M : Type} [AddCommMonoid M] (f : (Fin k →₀ ℕ) → M) :
    (∑ d ∈ P.support, f d) = ∑ i, f (e i) := by
  rw [← Finset.sum_attach P.support]
  exact (Fintype.sum_equiv e (fun i => f (e i)) (fun d => f d.val) (fun i => rfl)).symm

lemma reduce_to_affine (P : Poly k) (A : MatrixAt k r)
    (e : Fin (s+1) ≃ P.support) :
    ∃ (a : Fin (s+1) → ℤ) (B : MatrixAt s r),
      weight a = Local.mass P ∧ (∀ i, a i ≠ 0) ∧
      ∀ x, ‖evaluateAt P A x‖ = ‖evaluateAt (affine a) B x‖ := by
  let a := fun i => P.coeff (e i).val
  let v := fun i => freq A (e i).val
  let B : MatrixAt s r := fun i => v i.succ - v 0
  refine ⟨a,B,(cast_sum e (fun d => (P.coeff d).natAbs)).symm,
    fun i => MvPolynomial.mem_support_iff.mp (e i).property,?_⟩
  intro x
  have he : evaluateAt P A x = evaluateAt (affine a) B x * wave (v 0) x := by
    rw [evaluateAt,expand,cast_sum e,Fin.sum_univ_succ,affine_eval,add_mul,sum_mul]
    simp_rw [wave_compose]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,← wave_add,show B i + v 0 = v i.succ from sub_add_cancel _ _]
    rfl
  rw [he,norm_mul,wave_norm,mul_one]

lemma lengths {x : ℝ} {B : ℕ} (h : x ∈ budget B) :
    ∃ n < B, ∃ a : Fin (n+1) → ℤ, weight a ≤ B ∧ (∀ i, a i ≠ 0) ∧
      x ∈ genuine (affine a) 0 := by
  obtain ⟨k,P,hP,r,A,ha,_,rfl⟩ := h
  have hp : P ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx⟩ := ha
    simp [evaluateAt,evaluate,atTorus] at hx
  have hs := card_pos.mpr (MvPolynomial.support_nonempty.mpr hp)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' hs
  let e : Fin (n+1) ≃ P.support := Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨a,C,he,h0,hv⟩ := reduce_to_affine P A e
  have hl : n+1 ≤ weight a := by
    simpa [weight] using (Finset.sum_le_sum (s:=univ) (fun i _ =>
      show 1 ≤ (a i).natAbs from Int.natAbs_pos.mpr (h0 i)))
  refine ⟨n,by omega,a,he.trans_le hP,h0,r,C,?_,Nat.zero_le _,?_⟩
  · obtain ⟨z,hz⟩ := ha
    exact ⟨z,norm_ne_zero_iff.mp ((hv z).symm.trans_ne (norm_ne_zero_iff.mpr hz))⟩
  · exact integral_congr_ae (Eventually.of_forall fun z => congrArg Real.log (hv z).symm)

end Smyth.Length
