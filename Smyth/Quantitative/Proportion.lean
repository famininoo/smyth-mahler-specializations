import Smyth.Spectral.Ranks

/-!
Let n be the first length where the integer relation lattices differ.
The condition n ≤ R times the length of any common nonzero vector gives
a packing bound independent of n, the ranks and the matrix entries.
-/
noncomputable section
open Finset Smyth.Many
open scoped Classical
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι] {A : Columns κ ι} {B : Columns ρ ι}
  {R n : ℕ}

def Shared (A : Columns κ ι) (B : Columns ρ ι) (R n : ℕ) :=
  ∀ x, Hit A x → Hit B x → x ≠ 0 → n ≤ R * len x

def First (A : Columns κ ι) (B : Columns ρ ι) (n : ℕ) :=
  (∃ x, Different A B x ∧ len x = n) ∧ Initial A B n

def seats (ι : Type) [Fintype ι] (R : ℕ) := 2 * (4*R+1)^Fintype.card ι

lemma shared_pack {s : Finset (Vec ι)} (hc : ∀ v ∈ s, Hit A v ∧ len v ≤ 2*n)
    (_hn : 0 < n) (hshort : ∀ v, Hit A v → v ≠ 0 → n ≤ R * len v) :
    s.card ≤ (4*R+1)^Fintype.card ι := by
  let M := 4*R+1
  have hp : M ≠ 0 := Nat.succ_ne_zero _
  let : NeZero M := ⟨hp⟩
  let f (v : Vec ι) (i : ι) := (v i : ZMod M)
  have ht : Set.InjOn f ↑s := by
    intro v hv u hu he
    obtain ⟨hv₁,hv₂⟩ := hc v hv
    obtain ⟨hu₁,hu₂⟩ := hc u hu
    have hdiv (i : ι) : ∃ w : ℤ, u i - v i = (M:ℤ) * w :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp (congrFun he i)
    choose w hw using hdiv
    have heq : u-v = (M:ℤ) • w := funext hw
    have hh := hit_sub hu₁ hv₁
    rw [heq,hit_smul (Int.natCast_ne_zero.mpr hp)] at hh
    have hl := len_sub u v
    rw [heq,len_smul,Int.natAbs_natCast] at hl
    have hw₀ : w = 0 := by
      by_contra hne
      have hs := hshort w hh hne
      have hw' : 0 < len w := Nat.pos_of_ne_zero (fun h => hne (len_eq_zero.mp h))
      unfold M at hl
      nlinarith
    rw [hw₀,smul_zero] at heq
    exact (sub_eq_zero.mp heq).symm
  have hb := card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) ht
  simpa only [card_univ,Fintype.card_fun,ZMod.card] using hb

lemma shared_card (hr : 0 < R) (ha : Shared A B R n) (hn : 0 < n)
    (h : Initial A B n) : (Changes A B n).card ≤ seats ι R := by
  let s := Changes A B n
  let s₁ := s.filter (Hit A)
  let s₂ := s.filter (Hit B)
  have he : s ⊆ s₁ ∪ s₂ := by
    intro v hv
    have he := (mem_changes.mp hv).2
    rw [mem_union]
    unfold s₁ s₂
    rw [mem_filter,mem_filter]
    unfold Different at he
    tauto
  have hn' (v : Vec ι) (h₁ : Hit A v ∨ Hit B v) (h₂ : v ≠ 0) :
      n ≤ R * len v := by
    by_cases hh : Hit A v ↔ Hit B v
    · have hb := h₁.elim hh.mp id
      exact ha v (hh.mpr hb) hb h₂
    · exact (h v hh).trans (Nat.le_mul_of_pos_left _ hr)
  have h₁ : s₁.card ≤ (4*R+1)^Fintype.card ι :=
    shared_pack (A:=A) (fun v hv => ⟨(mem_filter.mp hv).2,
      (mem_changes.mp (mem_filter.mp hv).1).1⟩) hn (fun v hv => hn' v (Or.inl hv))
  have h₂ : s₂.card ≤ (4*R+1)^Fintype.card ι :=
    shared_pack (A:=B) (fun v hv => ⟨(mem_filter.mp hv).2,
      (mem_changes.mp (mem_filter.mp hv).1).1⟩) hn (fun v hv => hn' v (Or.inr hv))
  unfold seats
  rw [two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans (add_le_add h₁ h₂))

end Smyth.Spec
