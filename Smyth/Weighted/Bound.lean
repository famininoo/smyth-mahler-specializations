import Smyth.Weighted.Merge
import Smyth.Weighted.Eliminate

/-!
If a coordinate section of the common kernel has a short vector,
there is no need for a packing bound there. Otherwise it suffices
that its shortest length be comparable to the first difference.
-/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec.Family

variable {ι κ ρ : Type} [Fintype ι]
  {A : Columns κ ι} {B : Columns ρ ι}
  {n d L R : ℕ} {j : Finset ι}

def Tiny {j : Finset ι} (A : Columns κ (Coord j)) (B : Columns ρ (Coord j)) (R : ℕ) :=
  ∃ v, Hit A v ∧ Hit B v ∧ v ≠ 0 ∧ len v ≤ R

def Allowed (A : Columns κ ι) (B : Columns ρ ι) (R d : ℕ) :=
  ∀ j, Tiny (sectionMap A j) (sectionMap B j) R ∨
    Shared (sectionMap A j) (sectionMap B j) R d

def quota (ι : Type) [Fintype ι] (L R : ℕ) :=
  ∑ j : Finset ι, seats (Coord j) (L ^ Fintype.card ι * R)

lemma weighted_first (hL : 0 < L) (h : First A B d) :
    ∃ n, 0 < n ∧ n ≤ L ^ Fintype.card ι * d ∧
      (∀ j, Threshold (sectionMap A j) (sectionMap B j) (weight L j) n) ∧
      ∃ (j : Finset ι) (x : Vec (Coord j)),
        Different (sectionMap A j) (sectionMap B j) x ∧ weight L j * len x = n := by
  let P (n : ℕ) := ∃ (j : Finset ι) (x : Vec (Coord j)),
      Different (sectionMap A j) (sectionMap B j) x ∧ weight L j * len x = n
  obtain ⟨x,hx,hl⟩ := h.1
  have hw : Within univ x := by simp [Within]
  have he : P (L ^ Fintype.card ι * d) :=
    ⟨univ,shrink univ x,(diff_shrink hw).mpr hx,by rw [weight,card_univ,len_shrink hw,hl]⟩
  have hh : ∃ n, P n := ⟨_,he⟩
  have h₀ : 0 < Nat.find hh := by
    obtain ⟨j,v,hv,heq⟩ := Nat.find_spec hh
    have hv' : 0 < len v := by
      by_contra! hn
      have hz := len_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      simp [Different,hz] at hv
    exact (Nat.mul_pos (weight_pos hL j) hv').trans_eq heq
  exact ⟨_,h₀,Nat.find_min' hh he,
    fun s x hx => Nat.find_min' hh ⟨s,x,hx,rfl⟩,Nat.find_spec hh⟩

lemma event_bound (hr : 0 < R) (hL : 4*R < L)
    (hn : 0 < n) (hd : n ≤ L ^ Fintype.card ι * d)
    (hi : ∀ j, Threshold (sectionMap A j) (sectionMap B j) (weight L j) n)
    (hc : Allowed A B R d) :
    (events (sectionMap A) (sectionMap B) (weight L) n).card ≤ quota ι L R := by
  rw [event_card,quota]
  apply sum_le_sum
  intro j _
  have hp : 0 < L := by omega
  rcases hc j with ⟨y,hy,hy',hne,hl⟩|hs
  · rw [no_terms hi hn hL hy hy' hne hl,card_empty]
    exact Nat.zero_le _
  · apply trim_card (weight_pos hp _) hn (by positivity) (hi _)
    intro v ha hb hv
    have he := hs v ha hb hv
    rw [mul_assoc]
    exact hd.trans (Nat.mul_le_mul_left _
      (he.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (weight_pos hp _)))))

end Smyth.Spec.Family
