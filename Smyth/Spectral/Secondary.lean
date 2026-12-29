import Smyth.Spectral.Error
import Smyth.Spectral.Product
import Smyth.Local.Polynomial

/-! The auxiliary prime detectors contribute below the truncation threshold. -/
noncomputable section
open Finset Smyth.Many MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι]
variable {C n d : ℕ}

def pairLetter (t : Test ι) (e : Bool) : Vec ι :=
  if e then Pi.single t.2.1 (step t.2.2) else Pi.single t.1 (1:ℤ)

def pairWeight (l : ℕ) (e : Bool) := if e then l else 1

def pairVec (A : Columns κ ι) (t : Test ι) (e : Bool) :=
  if e then step t.2.2 • A t.2.1 else A t.1

lemma len_add (x y : Vec ι) : len (x+y) ≤ len x + len y := by
  unfold len
  rw [←sum_add_distrib]
  exact sum_le_sum (fun i _ => Int.natAbs_add_le _ _)

lemma letter_len (t : Test ι) (e : Bool) : len (pairLetter t e) = 1 := by
  have he (i : ι) (a : ℤ) : len (Pi.single i a) = a.natAbs := by
    rw [len,sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  unfold pairLetter
  split <;> rw [he] <;> simp [step]
  split <;> simp

lemma pair_length (t : Test ι) (f : Fin d → Bool) :
    len (∑ j, pairLetter t (f j)) ≤ d := by
  have he (s : Finset (Fin d)) : len (∑ j ∈ s, pairLetter t (f j)) ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [sum_insert hj,card_insert_of_notMem hj]
      refine (len_add _ _).trans ?_
      rw [letter_len]
      omega
  simpa using he univ

lemma pair_image (A : Columns κ ι) (t : Test ι) (f : Fin d → Bool) :
    imageVec A (∑ j, pairLetter t (f j)) = ∑ j, pairVec A t (f j) := by
  have he (i : ι) (a : ℤ) : imageVec A (Pi.single i a) = a • A i := by
    rw [imageVec,sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hm (e : Bool) : imageVec A (pairLetter t e) = pairVec A t e := by
    cases e <;> simp only [pairLetter,pairVec,if_true,Bool.false_eq_true,if_false,he,one_smul]
  simp_rw [←hm]
  unfold imageVec
  simp only [Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

lemma pair_gap (hC : 3 ≤ C) (l : Nat.Primes) : ∑ i, pairWeight l.val i < C * l.val := by
  simpa [Fintype.sum_bool,pairWeight] using Local.gap hC l.property

variable [Fintype κ] [Fintype ρ]
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

lemma inactive_pair {A : Columns κ ι} {B : Columns ρ ι} (hd : d < n) (hi : Initial A B n)
    (l : ℕ) (t : Test ι) (C : ℕ) :
    active (pairWeight l) (pairVec A t) C d = active (pairWeight l) (pairVec B t) C d := by
  unfold active
  refine sum_congr rfl (fun f _ => ?_)
  have he : (∑ j, pairVec A t (f j)) = 0 ↔ (∑ j, pairVec B t (f j)) = 0 := by
    rw [←pair_image,←pair_image]
    by_contra h
    exact (hi _ h).not_gt ((pair_length t f).trans_lt hd)
  simp only [he]

omit [Fintype ι] in
lemma pair_sample (A : Columns κ ι) (l C : ℕ) (t : Test ι) (x : κ → U) :
    sample (pairWeight l) (pairVec A t) (C*l) x =
    Real.log ‖Smyth.coeff (C*l) l (output A x t.1)
      (if t.2.2 then (output A x t.2.1)⁻¹ else output A x t.2.1)‖ := by
  simp only [sample,signal,Fintype.sum_bool,pairWeight,pairVec,if_true,Bool.false_eq_true,
    if_false,Nat.cast_one,one_mul,wave_step,twist,Smyth.coeff]
  rw [add_comm]
  rfl

omit [Fintype ι] in
lemma pair_ne (hC : 3 ≤ C) (l : Nat.Primes) (t : Test ι) (A : Columns κ ι) (x : κ → U) :
    ‖Smyth.coeff (C*l.val) l.val (output A x t.1)
      (if t.2.2 then (output A x t.2.1)⁻¹ else output A x t.2.1)‖ ≠ 0 := by
  apply norm_ne_zero_iff.mpr
  exact Smyth.coeff_ne (Local.gap hC l.property) (root_norm _).le (by split <;> simp [output])

lemma log_auxiliary (hC : 3 ≤ C) (l : Test ι → Nat.Primes)
    (A : Columns κ ι) (x : κ → U) :
    Real.log ‖atTorus (auxiliary C l) (output A x)‖ =
      ∑ t, sample (pairWeight (l t).val) (pairVec A t) (C*(l t).val) x := by
  rw [auxiliary_norm _ _ (x:=output A x) (fun _ => root_norm _),
    Real.log_prod (fun t _ => pair_ne hC (l t) t A x)]
  exact sum_congr rfl (fun _ _ => (pair_sample _ _ _ _ _).symm)

lemma aux_measure (hC : 3 ≤ C) (l : Test ι → Nat.Primes) (A : Columns κ ι) :
    matrixMeasure (auxiliary C l) A =
      ∑ t, value (pairWeight (l t).val) (pairVec A t) (C*(l t).val) := by
  unfold matrixMeasure
  simp_rw [log_auxiliary hC]
  exact integral_finsetSum _ (fun t _ => sample_integrable _ (pair_gap hC (l t)))

def secondaryCost (ι : Type) [Fintype ι] := (Fintype.card (Test ι)*4)*2

lemma aux_bound {A : Columns κ ι} {B : Columns ρ ι} (hC : 4 ≤ C)
    (l : Test ι → Nat.Primes) (hn : 0 < n) (hi : Initial A B n) :
    |matrixMeasure (auxiliary C l) A - matrixMeasure (auxiliary C l) B| * (C:ℝ)^n ≤
      (secondaryCost ι:ℝ)^n := by
  have hc : 3 ≤ C := by omega
  rw [aux_measure hc,aux_measure hc,←sum_sub_distrib]
  apply le_trans (b:=(univ : Finset (Test ι)).card * (4*(2:ℝ)^n))
  · apply sum_abs_scale _ _ (by positivity)
    intro t _
    have hl := (l t).property.one_lt
    have hval : (∑ i, pairWeight (l t).val i : ℕ)/(↑(C*(l t).val):ℝ) ≤ (↑(2:ℕ):ℝ)/C := by
      rw [Fintype.sum_bool]
      simp only [pairWeight,if_true,Bool.false_eq_true,if_false]
      have hp : 0 < C := by omega
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact_mod_cast (show ((l t).val + 1) * C ≤ 2 * (C * (l t).val) by nlinarith)
    have he := diff_approx (pairVec A t) (pairVec B t) (pair_gap hc (l t)) (by omega : 0 < C)
      hC hval hn (le_refl n)
    have eq := sum_congr (s₁:=range n) rfl (fun d hd =>
      inactive_pair (mem_range.mp hd) hi (l t).val t (C*(l t).val))
    rw [eq,sub_self,add_zero] at he
    simpa using he
  · unfold secondaryCost
    rw [card_univ,Nat.cast_mul (Fintype.card _*4),mul_pow]
    have hp := Nat.le_self_pow hn.ne' (Fintype.card (Test ι)*4)
    push_cast at *
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)

end Smyth.Spec
