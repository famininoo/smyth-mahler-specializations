import Smyth.Quantitative.Result

/-!
Short differences when the weights of the individual factors are
positive integral multiples of the ordinary length.
-/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι]
  {A : Columns κ ι} {B : Columns ρ ι} {x : Vec ι} {m n R : ℕ}

def trim (A : Columns κ ι) (B : Columns ρ ι) (m n : ℕ) :=
  (Changes A B n).filter (fun x => m * len x ≤ 2*n)

lemma mem_trim (hm : 0 < m) :
    x ∈ trim A B m n ↔ m * len x ≤ 2*n ∧ Different A B x := by
  rw [trim,mem_filter,mem_changes]
  have h := Nat.le_mul_of_pos_left (len x) hm
  exact ⟨fun h' => ⟨h'.2,h'.1.2⟩,fun h' => ⟨⟨h.trans h'.1,h'.2⟩,h'.1⟩⟩

def Threshold (A : Columns κ ι) (B : Columns ρ ι) (m n : ℕ) :=
  ∀ v, Different A B v → n ≤ m * len v

def Common (A : Columns κ ι) (B : Columns ρ ι) (m n R : ℕ) :=
  ∀ v, Hit A v → Hit B v → v ≠ 0 → n ≤ R * (m * len v)

lemma trim_card (hm : 0 < m) (hn : 0 < n) (hr : 0 < R)
    (hd : Threshold A B m n) (hc : Common A B m n R) :
    (trim A B m n).card ≤ seats ι R := by
  let l := (n-1)/m + 1
  have hl : 0 < l := Nat.succ_pos _
  have hh (d : ℕ) : l ≤ d ↔ n ≤ m*d := by
    have he : (n-1)/m < d ↔ n-1 < d*m := Nat.div_lt_iff_lt_mul hm
    unfold l
    rw [mul_comm m d]
    omega
  have ht : Initial A B l := fun x hx => (hh _).mpr (hd x hx)
  have hs : Shared A B R l := by
    intro v ha hb hnz
    rw [hh,mul_left_comm]
    exact hc v ha hb hnz
  refine le_trans (card_le_card ?_) (shared_card hr hs hl ht)
  intro x hx
  obtain ⟨h₁,h₂⟩ := (mem_trim hm).mp hx
  have hh' := (hh l).mp le_rfl
  apply mem_changes.mpr
  refine ⟨(Nat.le_of_mul_le_mul_left ?_ hm),h₂⟩
  rw [mul_left_comm]
  exact h₁.trans (Nat.mul_le_mul_left _ hh')

def stretch (m : ℕ) (x : Vec ι) := m * len x

def numer (A : Columns κ ι) (B : Columns ρ ι) (m : ℕ) (x : Vec ι) :=
  (m:ℤ) * coeff A B x

lemma numer_ne (hm : 0 < m) (hx : x ∈ trim A B m n) : numer A B m x ≠ 0 :=
  mul_ne_zero (Int.natCast_ne_zero.mpr hm.ne') (coeff_ne ((mem_trim hm).mp hx).2)

lemma scale_mass (hm : 0 < m) (A : Columns κ ι) (B : Columns ρ ι)
    (p : Labels ι) (x : Vec ι) (t : ℕ) :
    mass (stretch m) (code p) (numer A B m) x t =
      mass len (code p) (coeff A B) x t := by
  unfold mass stretch numer
  push_cast
  rw [mul_assoc,mul_div_mul_left _ _ (by positivity)]

lemma scale_entry (hm : 0 < m) (A : Columns κ ι) (B : Columns ρ ι)
    (p : Labels ι) (K N : ℕ) (x : Vec ι) (t : ℕ) :
    entry (stretch m) (code p) (numer A B m) K N x t =
      entry len (code p) (coeff A B) K (N^m) x t := by
  rw [entry,scale_mass hm,entry,Nat.cast_pow,←pow_mul,stretch,mul_left_comm]

lemma scaled_mass_bound {p : Labels ι} {K W : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Controls p K W) (hc : (trim A B m n).card ≤ K) :
    ∑ t ∈ range (T K), ∑ i ∈ trim A B m n,
        |mass (stretch m) (code p) (numer A B m) i t| ≤ (shortCost ι K W:ℝ)^n := by
  let S := trim A B m n
  have hb (t : ℕ) (ht : t ∈ range (T K)) (v) (hv : v ∈ S) :
      |mass (stretch m) (code p) (numer A B m) v t| ≤ (shortBase ι W:ℝ)^n := by
    obtain ⟨h₁,h₂⟩ := (mem_trim hm).mp hv
    have hz : 0 < len v := by
      by_contra! h
      have hve := len_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      simp [Different,hve] at h₂
    have he : (1:ℝ) ≤ len v := by exact_mod_cast hz
    rw [scale_mass hm,mass,abs_div,abs_mul,coeff_abs h₂,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (code p v:ℝ)^t),abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_trans (div_le_self (by positivity) he)
    exact_mod_cast short_bound h (mem_range.mp ht) hn ((Nat.le_mul_of_pos_left _ hm).trans h₁)
  calc
    _ ≤ ∑ _t ∈ range (T K), ∑ _x ∈ S, (shortBase ι W:ℝ)^n :=
      sum_le_sum (fun t ht => sum_le_sum (hb t ht))
    _ = (T K:ℝ) * S.card * (shortBase ι W:ℝ)^n := by
      simp only [sum_const,card_range,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      unfold shortCost
      rw [Nat.cast_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Nat.mul_le_mul_left (T K) hc).trans (Nat.le_self_pow hn.ne' _))
        (by positivity)

end Smyth.Spec
