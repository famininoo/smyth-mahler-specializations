import Smyth.Levels.Lower

/-! A general one-step criterion for simultaneous recovery from the
sum of the measures on a finite list of projections. -/
noncomputable section
open Smyth.Many Smyth.Spec.Family Smyth.Spec.Chart Finset
open scoped Classical
namespace Smyth.Spec.Levels

variable {J κ ρ : Type} [Fintype J] {ν : J → Type} [∀ j, Fintype (ν j)]
  {A : Maps ν κ} {B : Maps ν ρ}

lemma step_card {ι : Type} [Fintype ι] {A : Columns κ ι} {B : Columns ρ ι} {n : ℕ}
    (h : Same A B ∨ Apart A B) (hn : 0 < n) (hi : Initial A B n) :
    (trim A B 1 n).card ≤ capacity ι := by
  refine (card_le_card (filter_subset _ _)).trans ?_
  rcases h with h|h
  · have he : Changes A B n = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => (mem_changes.mp hx).2 (h x))
    rw [he,card_empty]
    exact Nat.zero_le _
  · exact changes_card h hn hi

theorem step_measure [Fintype κ] [Fintype ρ] (s : Schedule ν)
    (h : ∀ j, Same (A j) (B j) ∨ Apart (A j) (B j))
    (he : result A s.p (fun _ => 1) (caps ν) s.N =
      result B s.p (fun _ => 1) (caps ν) s.N) :
    ∀ j, Same (A j) (B j) := by
  by_contra hbad
  obtain ⟨n,hn,hi,u,v,hv,hl⟩ := thin_first hbad
  have hc : (events A B (fun _ => 1) n).card ≤ caps ν := by
    rw [event_card,caps]
    exact sum_le_sum (fun j _ => step_card (h j) hn (hi j))
  have ht (j : J) : Threshold (A j) (B j) 1 n := by
    simpa [Threshold,Initial] using hi j
  have hh := Family.gap s.h s.dom s.large s.dv (fun _ => Nat.one_pos) hn ht hc hv
    ((one_mul _).trans hl)
  rw [he,sub_self,abs_zero,zero_mul] at hh
  exact (by norm_num at hh)

end Smyth.Spec.Levels
