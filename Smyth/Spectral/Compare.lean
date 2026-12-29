import Smyth.Spectral.Construction

/-!
The resulting polynomial separates any two different kernels with few
short differences, including kernels which meet trivially. Strict inclusion
of kernels gives a strict comparison with no sparsity assumption.
-/
noncomputable section
open Finset Smyth.Many
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι]
variable {A : Columns κ ι} {B : Columns ρ ι}

def Same (A : Columns κ ι) (B : Columns ρ ι) := ∀ x, Hit A x ↔ Hit B x

lemma smallest_change (h : ¬Same A B) :
    ∃ n, 0 < n ∧ Initial A B n ∧ ∃ x ∈ Changes A B n, len x = n := by
  unfold Same at h
  exact first_change (not_forall.mp h)

lemma abscost {K J : ℕ} : 2*J ≤ ceiling K J := by
  unfold ceiling
  rw [two_mul]
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma mono_term (h : ∀ v, Hit A v → Hit B v)
    {n : ℕ} {x : Vec ι} (hx : x ∈ Changes A B n) : coeff A B x = -(mult x:ℤ) := by
  have hd := (mem_changes.mp hx).2
  have hb : Hit B x := by
    by_contra he
    exact hd ⟨h x,fun e => False.elim (he e)⟩
  have ha : ¬ Hit A x := fun he => hd ⟨h x,fun _ => he⟩
  simp [coeff,bit,ha,hb]

lemma leading (h : ∀ v, Hit A v → Hit B v) {n : ℕ} (hn : 0 < n)
    {x : Vec ι} (hx : x ∈ Changes A B n) (he : len x = n)
    (p : Labels ι) (K : ℕ) {N : ℕ} (hN : 0 < N) :
    1 ≤ -total (Changes A B n) len (code p) (coeff A B) K N * n * (N:ℝ)^(Q K*n) := by
  let S := Changes A B n
  let f (t) (v) := -entry len (code p) (coeff A B) K N v t
  have hp (t) (v) (hv : v ∈ S) : 0 ≤ f t v := by
    unfold f entry mass
    rw [mono_term h hv,Int.cast_neg,neg_mul,neg_div,neg_div,neg_neg]
    positivity
  have hs : f 0 x ≤ -total S len (code p) (coeff A B) K N := by
    unfold total
    simp_rw [←sum_neg_distrib]
    exact (single_le_sum (f:=f 0) (hp 0) hx).trans
      (single_le_sum (f:=fun t => ∑ v ∈ S, f t v)
        (fun t _ => sum_nonneg (hp t)) (mem_range.mpr (tpos K)))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ n))
    (by positivity : (0:ℝ) ≤ (N:ℝ)^(Q K*n)))
  have hz : q K 0 = Q K := by simp [q,b,Q]
  unfold f entry mass
  simp only [mono_term h hx,Int.cast_neg,Int.cast_natCast,pow_zero,mul_one,hz,he,neg_div,neg_neg]
  apply le_trans (b:=(mult x:ℝ)) (by exact_mod_cast mult_pos x)
  exact le_of_eq (by field_simp)

namespace Data

variable (r : Data ι) [Fintype κ] [Fintype ρ]

lemma budget : 2*cost ι r.W < r.N := abscost.trans_lt r.large

theorem sparse {n : ℕ} (hn : 0 < n) (hi : Initial A B n)
    (hc : (Changes A B n).card ≤ capacity ι) {x : Vec ι}
    (hx : x ∈ Changes A B n) (he : len x = n) :
    matrixMeasure r.P A ≠ matrixMeasure r.P B := by
  intro hm
  have ht := r.error hn hi
  rw [hm,sub_self,zero_add] at ht
  have hw := mass_bound r.h hn hc hi
  have he' : (shortCost ι (capacity ι) r.W:ℝ)^n ≤ (cost ι r.W:ℝ)^n := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_add_left _ _
  have hf := decode hn hc (fun _ h => hi _ (mem_changes.mp h).2)
    (fun _ h => (mem_changes.mp h).1) r.large (hw.trans he') ht
    (code_base_injective r.p r.dv r.n_pos _).injOn hx he (code_pos _ _)
  exact coeff_ne (mem_changes.mp hx).2 hf

theorem disjoint (ha : Apart A B) (hm : matrixMeasure r.P A = matrixMeasure r.P B) :
    Same A B := by
  by_contra h
  obtain ⟨n,hn,hi,x,hx,he⟩ := smallest_change h
  exact r.sparse hn hi (changes_card ha hn hi) hx he hm

theorem decreasing (h : ∀ v, Hit A v → Hit B v) (hne : ¬Same A B) :
    matrixMeasure r.P B < matrixMeasure r.P A := by
  obtain ⟨n,hn,hi,x,hx,he⟩ := smallest_change hne
  have ha := leading h hn hx he r.p (capacity ι) r.n_pos
  have hb := r.error hn hi
  let L := total (Changes A B n) len (code r.p) (coeff A B) (capacity ι) r.N
  let q₀ := Q (capacity ι)
  let z := (r.N:ℝ)^(q₀*n)
  let e := matrixMeasure r.P A - matrixMeasure r.P B + L
  have hp := r.n_pos
  have hq : 0 < z := by unfold z;positivity
  change 1 ≤ -L * n * z at ha
  rw [show 2*Q (capacity ι)*n = q₀*n + q₀*n by unfold q₀; ring,pow_add] at hb
  change |e| * (z*z) ≤ (cost ι r.W:ℝ)^n at hb
  by_contra! hbad
  have hc : -L ≤ |e| := by unfold e; linarith [neg_le_abs (matrixMeasure r.P A - matrixMeasure r.P B + L)]
  have ht : z ≤ (n:ℝ)*(cost ι r.W:ℝ)^n := by
    calc
      _ ≤ -L * n * z * z := by simpa using mul_le_mul_of_nonneg_right ha hq.le
      _ = (n:ℝ) * (-L * (z*z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hb) (by positivity)
  have hi' : (n:ℝ) ≤ 2^n := by
    exact_mod_cast (show n ≤ 2^n by have := nat_two_pow hn; omega)
  have hu : (2:ℝ)^n * (cost ι r.W:ℝ)^n < z := by
    rw [←mul_pow]
    unfold z
    apply lt_of_lt_of_le (b:=(r.N:ℝ)^n)
    · exact pow_lt_pow_left₀ (by exact_mod_cast r.budget) (by positivity) hn.ne'
    · exact pow_le_pow_right₀ (by exact_mod_cast hp) (Nat.le_mul_of_pos_left _ (qpos _))
  exact hu.not_ge (ht.trans (mul_le_mul_of_nonneg_right hi' (by positivity)))

theorem same (h : Same A B) : matrixMeasure r.P A = matrixMeasure r.P B := by
  have hp := r.n_pos
  have hs : cost ι r.W < scale ι r.N :=
    (lt_of_le_of_lt (by omega) r.budget).trans_le (scale_ge _ _)
  have hp' : 0 < scale ι r.N := by omega
  let y := (cost ι r.W:ℝ) / scale ι r.N
  have hy : y < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hs)
  by_contra hne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne)) hy
  have hnt : y^(n+1) < |matrixMeasure r.P A - matrixMeasure r.P B| :=
    (pow_le_pow_of_le_one (by unfold y;positivity) hy.le (Nat.le_succ n)).trans_lt hn
  have hi : Initial A B (n+1) := fun x he => False.elim (he (h x))
  have hc : Changes A B (n+1) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun x hx => (mem_changes.mp hx).2 (h x))
  have hb := r.error (by omega) hi
  rw [hc,total] at hb
  simp only [sum_empty,sum_const_zero,add_zero] at hb
  unfold y at hnt
  rw [div_pow,div_lt_iff₀ (by positivity),scale,Nat.cast_pow,←pow_mul] at hnt
  exact hnt.not_ge hb

end Data
end Smyth.Spec
