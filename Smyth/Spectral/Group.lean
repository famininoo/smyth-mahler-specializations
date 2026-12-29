import Smyth.Spectral.Words
import Smyth.Spectral.Character

/-!
Collect the Fourier expansion for a pair of substitutions. The differences
of two matrix integrals are supported on their symmetric difference of
integer relations.
-/
noncomputable section
open Finset Smyth.Many
open scoped Classical
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι]

def amount (p : Labels ι) (t : ℕ) (σ : ι → Bool) (i : ι) := prime p i (σ i)^t

def columns (A : Columns κ ι) (σ : ι → Bool) (i : ι) := step (σ i) • A i

def bit (A : Columns κ ι) (x : Vec ι) : ℤ := if Hit A x then 1 else 0

def coeff (A : Columns κ ι) (B : Columns ρ ι) (x : Vec ι) : ℤ :=
  (bit A x - bit B x) * mult x

def singletonTerm (A : Columns κ ι) (p : Labels ι) (K N t : ℕ) (x : Vec ι) :=
  (bit A x : ℝ) * (code p x:ℝ)^t / (len x:ℝ) / (N:ℝ)^(q K t * len x)

variable {A : Columns κ ι} {B : Columns ρ ι} {n d : ℕ} {x : Vec ι}

lemma bit_eq : bit A x = bit B x ↔ (Hit A x ↔ Hit B x) := by
  by_cases ha : Hit A x <;> by_cases hb : Hit B x <;> simp [bit,ha,hb]

lemma coeff_ne (hx : Different A B x) : coeff A B x ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (fun e => hx (bit_eq.mp e)))
    (Int.natCast_ne_zero.mpr (mult_pos x).ne')

lemma coeff_abs (hx : Different A B x) : |(coeff A B x:ℝ)| = (mult x:ℝ) := by
  unfold Different at hx
  unfold coeff bit
  by_cases ha : Hit A x <;> by_cases hb : Hit B x <;> simp_all

lemma entry_eq (A : Columns κ ι) (B : Columns ρ ι) (p : Labels ι)
    (K N t : ℕ) (x : Vec ι) :
    entry len (code p) (coeff A B) K N x t =
    (mult x:ℝ) * (singletonTerm A p K N t x - singletonTerm B p K N t x) := by
  unfold entry mass coeff singletonTerm
  push_cast
  ring

lemma sum_active [Fintype κ] (A : Columns κ ι) (p : Labels ι) (K N t d : ℕ) :
    (∑ σ, active (amount p t σ) (columns A σ) (N ^ q K t) d) =
      ∑ z : (ι → Bool) × (Fin d → ι), singletonTerm A p K N t (signed z.1 z.2) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun σ _ => ?_)
  unfold active
  refine sum_congr rfl (fun f _ => ?_)
  have ha : (∏ j, amount p t σ (f j)) = (code p (signed σ f))^t := by
    rw [signed_code,←Finset.prod_pow]
    rfl
  rw [ha]
  unfold singletonTerm bit Hit
  rw [signed_len,signed_map]
  unfold columns
  split <;> simp [pow_mul]

lemma active_difference [Fintype κ] [Fintype ρ] (A : Columns κ ι) (B : Columns ρ ι)
    (p : Labels ι) (K N t : ℕ) (hd : d ≤ 2*n) :
    (∑ σ, active (amount p t σ) (columns A σ) (N ^ q K t) d) -
    (∑ σ, active (amount p t σ) (columns B σ) (N ^ q K t) d) =
    ∑ x ∈ Changes A B n with len x = d, entry len (code p) (coeff A B) K N x t := by
  rw [sum_active,sum_active,←sum_sub_distrib]
  let S := (Changes A B n).filter (fun x => len x = d)
  let f (z : (ι → Bool) × (Fin d → ι)) := signed z.1 z.2
  let term (x : Vec ι) := singletonTerm A p K N t x - singletonTerm B p K N t x
  have h (z) (_ : z ∈ univ) (hz : f z ∉ S) : term (f z) = 0 := by
    have he : len (f z) = d := signed_len _ _
    have hb : bit A (f z) = bit B (f z) := by
      apply bit_eq.mpr
      by_contra hne
      exact hz (mem_filter.mpr ⟨mem_changes.mpr ⟨he.trans_le hd,hne⟩,he⟩)
    simp [term,singletonTerm,hb]
  change (∑ z, term (f z)) = ∑ x ∈ S, _
  rw [←sum_filter_of_ne (p:=fun z => f z ∈ S) (fun z hz hn =>
    by by_contra he; exact hn (h z hz he)),
      ←sum_fiberwise_eq_sum_filter univ S f (fun z => term (f z))]
  refine sum_congr rfl (fun x hx => ?_)
  have hl := (mem_filter.mp hx).2
  rw [entry_eq]
  change _ = (mult x:ℝ) * term x
  rw [mult_eq x hl]
  rw [←nsmul_eq_mul, ←sum_const]
  apply sum_congr rfl
  intro z hz
  exact congrArg term (mem_filter.mp hz).2

lemma combine [Fintype κ] [Fintype ρ] (A : Columns κ ι) (B : Columns ρ ι)
    (p : Labels ι) (K N t n : ℕ) :
    (∑ σ, ∑ d ∈ range (2*n+1), active (amount p t σ) (columns A σ) (N ^ q K t) d) -
    (∑ σ, ∑ d ∈ range (2*n+1), active (amount p t σ) (columns B σ) (N ^ q K t) d) =
    ∑ x ∈ Changes A B n, entry len (code p) (coeff A B) K N x t := by
  rw [sum_comm, sum_comm (s:=univ) (t:=range (2*n+1)), ←sum_sub_distrib]
  rw [←sum_fiberwise_of_maps_to (t:=range (2*n+1)) (g:=len)
    (s:=Changes A B n) (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_changes.mp hx).1))
    (fun x => entry len (code p) (coeff A B) K N x t)]
  exact sum_congr rfl (fun d hd => active_difference A B p K N t
    (Nat.le_of_lt_succ (mem_range.mp hd)))

end Smyth.Spec
