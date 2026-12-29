import Smyth.Charts.Linear
/-! A single product can separate all components of a finite list of
corank-zero or corank-one projections, independently of the ambient rank. -/
noncomputable section
open Smyth.Many Smyth.Spec.Family Finset
open scoped Classical
namespace Smyth.Spec.Chart

variable {J κ ρ : Type} [Fintype J] {ν : J → Type} [∀ j, Fintype (ν j)]
  {K N W n : ℕ} {p : Tag ν} {A : Maps ν κ} {B : Maps ν ρ}

def caps (ν : J → Type) [∀ j, Fintype (ν j)] : ℕ :=
  ∑ j, capacity (ν j)

lemma thin_card {ι : Type} [Fintype ι] {A : Columns κ ι} {B : Columns ρ ι}
    (ha : Thin A) (hb : Thin B) (hn : 0 < n) (hi : Initial A B n) :
    (trim A B 1 n).card ≤ capacity ι := by
  have he := filter_subset (fun v => 1*len v ≤ 2*n) (Changes A B n)
  refine (card_le_card he).trans ?_
  by_cases h : Apart A B
  · exact changes_card h hn hi
  have h' : ¬Apart B A := fun h' => h (fun v hv hw => h' v hw hv)
  have e : Changes A B n = ∅ := eq_empty_iff_forall_notMem.mpr (by
    intro x hx
    exact (mem_changes.mp hx).2 ⟨thin_le ha h _,thin_le hb h' _⟩)
  rw [e,card_empty]
  exact Nat.zero_le _

lemma thin_first (h : ¬ ∀ j, Same (A j) (B j)) :
    ∃ n, 0 < n ∧ (∀ j, Initial (A j) (B j) n) ∧
      ∃ (u : J) (v : Vec (ν u)), Different (A u) (B u) v ∧ len v = n := by
  let P (n : ℕ) := ∃ (u : J) (v : Vec (ν u)), Different (A u) (B u) v ∧ len v = n
  have hp : ∃ n, P n := by
    obtain ⟨u,hu⟩ := not_forall.mp h
    obtain ⟨v,hv⟩ := not_forall.mp hu
    exact ⟨_,u,v,hv,rfl⟩
  obtain ⟨u,v,hv,he⟩ := Nat.find_spec hp
  have hv' : 0 < len v := by
    by_contra! hn
    have hz := len_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    simp [Different,hz] at hv
  exact ⟨_,hv'.trans_eq he,fun j x hx => Nat.find_min' hp ⟨j,x,hx,rfl⟩,u,v,hv,he⟩

structure Schedule (ν : J → Type) [∀ j, Fintype (ν j)] where
  p : Tag ν
  W : ℕ
  N : ℕ
  h : ∀ j, Controls (part p j) (caps ν) W
  dom : 2 * W ≤ N
  large : ceiling (caps ν) (budget ν (caps ν) W) < N
  dv : (p none).val ∣ N

lemma schedule (ν : J → Type) [∀ j, Fintype (ν j)] : Nonempty (Schedule ν) := by
  let p : Tag ν := labels _
  choose w hw using fun j => controls (part p j) (caps ν)
  let W := 2 + ∑ j,w j
  have h (j) : Controls (part p j) (caps ν) W := by
    refine ⟨Nat.le_add_right _ _,fun t ht σ => ?_⟩
    exact ((hw j).2 t ht σ).trans
      ((single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (Nat.le_add_left _ _))
  let c := ceiling (caps ν) (budget ν (caps ν) W)
  let N := (p none).val * (c + 2*W + 1)
  have he : c+2*W+1 ≤ N := Nat.le_mul_of_pos_left _ (p none).property.pos
  exact ⟨p,W,N,h,by omega,by change c < N;omega,dvd_mul_right _ _⟩

variable [Fintype κ] [Fintype ρ]

theorem Schedule.simultaneous (s : Schedule ν) (ha : ∀ j, Thin (A j)) (hb : ∀ j, Thin (B j))
    (he : result A s.p (fun _ => 1) (caps ν) s.N =
      result B s.p (fun _ => 1) (caps ν) s.N) :
    ∀ j, Same (A j) (B j) := by
  by_contra h
  obtain ⟨n,hn,hi,u,v,hv,hl⟩ := thin_first h
  have hc : (events A B (fun _ => 1) n).card ≤ caps ν := by
    rw [event_card,caps]
    exact sum_le_sum (fun j _ => thin_card (ha j) (hb j) hn (hi j))
  have ht (j : J) : Threshold (A j) (B j) 1 n := by
    simpa [Threshold,Initial] using hi j
  have hh := Family.gap s.h s.dom s.large s.dv (fun _ => Nat.one_pos) hn ht hc hv
    ((one_mul _).trans hl)
  rw [he,sub_self,abs_zero,zero_mul] at hh
  exact (by norm_num at hh)

end Smyth.Spec.Chart
