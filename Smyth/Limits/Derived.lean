import Smyth.Limits.Compact

/-!
# The successive derived sets and the absence of decreasing sequences

If the measure strictly decreases as the relation kernel grows, its
accumulation points have an exact rank description. This needs no
injectivity assumption for incomparable kernels.
-/
noncomputable section
open Smyth.Many Smyth.Spec Filter
open scoped Classical Topology
namespace Smyth.Limits

variable {k r s : ℕ}

open RelSpace
variable {F : RelSpace k → ℝ} {n : ℕ}

theorem upper (hF : ContinuousTests F) (n : ℕ) :
    derivedSet (stratum F n) ⊆ stratum F (max 2 (n+1)) := by
  intro y hy
  obtain ⟨K,L,hn,hp,hl,e,_⟩ := hF.accumulation hy
  exact ⟨K,by have := strict hl;omega,e⟩

theorem closed (hF : ContinuousTests F) (n : ℕ) : IsClosed (stratum F n) := by
  apply (isClosed_iff_derivedSet_subset _).mpr
  intro x hx
  obtain ⟨K,hK,e⟩ := upper hF n hx
  exact ⟨K,by omega,e⟩

theorem lower (hF : ContinuousTests F) (hm : StrictAnti F) (n : ℕ) :
    stratum F (max 2 (n+1)) ⊆ derivedSet (stratum F n) := by
  rintro x ⟨K,hk,rfl⟩
  obtain ⟨f,hf,hx⟩ := approximants K (by omega)
  rw [mem_derivedSet,accPt_iff_nhds]
  intro U hu
  obtain ⟨l,hl⟩ := (hF.converges hx).eventually hu |>.exists
  exact ⟨_,⟨hl,⟨f l,by have := (hf l).2;omega,rfl⟩⟩,(hm (hf l).1).ne⟩

theorem derived (hF : ContinuousTests F) (hm : StrictAnti F) (n : ℕ) :
    derivedSet (stratum F n) = stratum F (max 2 (n+1)) :=
  Set.Subset.antisymm (upper hF n) (lower hF hm n)

theorem iterated (hF : ContinuousTests F) (hm : StrictAnti F) (j : ℕ) :
    derivedSet^[j+1] (stratum F 0) = stratum F (j+2) := by
  induction j with
  | zero => exact derived hF hm 0
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,derived hF hm,max_eq_right (by omega)]

theorem top_singleton (F : RelSpace k → ℝ) : stratum F k = {F (origin k)} := by
  ext x
  constructor
  · rintro ⟨K,hk,rfl⟩
    rw [max_dim _ hk];rfl
  · rintro rfl
    exact ⟨origin k,(origin_dim k).ge,rfl⟩

theorem empty (F : RelSpace k → ℝ) : stratum F (k+1) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨K,hk,_⟩
  exact hk.not_gt (Nat.lt_succ_of_le K.dim_le)

theorem well_ordered (hF : ContinuousTests F) (hm : StrictAnti F) :
    (stratum F 0).WellFoundedOn (· < ·) := by
  rw [Set.wellFoundedOn_iff_no_descending_seq]
  intro f hh
  choose g _ hg using hh
  obtain ⟨u,hu⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let K := RelSpace.limit g u
  have ht : Tendsto f (u:Filter ℕ) (𝓝 (F K)) :=
    (hF.limit g u).congr' (Eventually.of_forall hg)
  obtain ⟨i,hi⟩ := (RelSpace.eventual_subset g u).exists
  have e : F K ≤ f (i+1) := by
    apply le_of_tendsto ht
    exact (eventually_ge_atTop (i+1) |>.filter_mono hu).mono
      (fun j hj => (eq_or_lt_of_le hj).elim (by rintro rfl; exact le_rfl)
        (fun h => (f.map_rel_iff.mpr h).le))
  have lt : f (i+1) < f i := f.map_rel_iff.mpr (Nat.lt_succ_self _)
  have he : f i ≤ F K := by rw [← hg]; exact hm.antitone hi
  exact lt.not_ge (he.trans e)

end Smyth.Limits
