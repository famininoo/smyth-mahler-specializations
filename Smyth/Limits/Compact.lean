import Smyth.Limits.Compression
import Mathlib.Topology.DerivedSet
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Compactness for the relation test topology

For a sequence, or an arbitrary filter, a test is membership of a single
integer vector in the kernel. The ultralimit is saturated. Noetherianity
implies that, eventually, every relation of the limit holds simultaneously.
-/
noncomputable section
open Smyth.Many Smyth.Spec Filter
open scoped Classical Topology
namespace Smyth.Limits

variable {k r s : ℕ}

namespace RelSpace
variable {α : Type}

def limit (f : α → RelSpace k) (u : Ultrafilter α) : RelSpace k :=
  ⟨{ carrier := {x | ∀ᶠ i in (u:Filter α), x ∈ (f i).val}
     zero_mem' := Eventually.of_forall fun i => (f i).val.zero_mem
     add_mem' := fun hx hy => (hx.and hy).mono (fun i h => (f i).val.add_mem h.1 h.2)
     smul_mem' := fun a _ hx => hx.mono (fun i h => (f i).val.smul_mem a h) },
    fun a ha x h => h.mono (fun i h => (f i).property a ha x h)⟩

theorem pointwise (f : α → RelSpace k) (u : Ultrafilter α) (x : V k) :
    ∀ᶠ i in (u:Filter α), x ∈ (f i).val ↔ x ∈ (limit f u).val := by
  by_cases h : x ∈ (limit f u).val
  · have hx : ∀ᶠ i in (u:Filter α), x ∈ (f i).val := h
    exact hx.mono (fun _ hi => iff_of_true hi h)
  · have hx : ∀ᶠ i in (u:Filter α), x ∉ (f i).val := Ultrafilter.compl_mem_iff_notMem.mpr h
    exact hx.mono (fun _ hi => iff_of_false hi h)

theorem eventual_subset (f : α → RelSpace k) (u : Ultrafilter α) :
    ∀ᶠ i in (u:Filter α), limit f u ≤ f i := by
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (limit f u).val)
  have h : ∀ᶠ i in (u:Filter α), ∀ x ∈ s, x ∈ (f i).val := by
    rw [eventually_all_finite hs]
    intro x hx
    exact (pointwise f u x).mono fun _ hi => hi.mpr (by rw [← he];exact Submodule.subset_span hx)
  filter_upwards [h] with i hi
  change (limit f u).val ≤ (f i).val
  rw [← he,Submodule.span_le]
  exact fun _ hx => hi _ hx

end RelSpace

def ContinuousTests (F : RelSpace k → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset (V k), ∀ K L : RelSpace k,
    (∀ x ∈ S, x ∈ K.val ↔ x ∈ L.val) → |F K - F L| < ε

/-- Values attained at quotient dimension at least n. -/
def stratum (F : RelSpace k → ℝ) (n : ℕ) : Set ℝ :=
  {y | ∃ K : RelSpace k, n ≤ K.dim ∧ F K = y}

variable {F : RelSpace k → ℝ}

lemma ContinuousTests.converges (hF : ContinuousTests F) {α : Type} {l : Filter α}
    {f : α → RelSpace k} {K : RelSpace k} (h : ∀ x, ∀ᶠ i in l, x ∈ (f i).val ↔ x ∈ K.val) :
    Tendsto (fun i => F (f i)) l (𝓝 (F K)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨S,hS⟩ := hF ε he
  have hh : ∀ᶠ i in l, ∀ x ∈ S, x ∈ (f i).val ↔ x ∈ K.val :=
    (eventually_all_finset S).mpr fun x _ => h x
  filter_upwards [hh] with i hi
  rw [Real.dist_eq]
  exact hS _ _ hi

lemma ContinuousTests.limit (hF : ContinuousTests F) {α : Type} (f : α → RelSpace k)
    (u : Ultrafilter α) :
    Tendsto (fun i => F (f i)) (u:Filter α) (𝓝 (F (RelSpace.limit f u))) :=
  hF.converges (RelSpace.pointwise f u)

theorem ContinuousTests.accumulation (hF : ContinuousTests F) {n : ℕ} {y : ℝ}
    (h : y ∈ derivedSet (stratum F n)) :
    ∃ K L : RelSpace k, n ≤ L.dim ∧ 0 < L.dim ∧ K < L ∧ F K = y ∧ F L ≠ y := by
  let s := {t | t ≠ y ∧ t ∈ stratum F n}
  have hf : ∃ᶠ t in 𝓝 y, t ∈ s := accPt_iff_frequently.mp h
  have hn : NeBot (𝓝 y ⊓ 𝓟 s) := frequently_mem_iff_neBot.mp hf
  obtain ⟨u,hu⟩ := exists_ultrafilter_le (𝓝 y ⊓ 𝓟 s)
  have e : ∀ᶠ t in (u:Filter ℝ), t ∈ s := le_principal_iff.mp (hu.trans inf_le_right)
  have ex (t : ℝ) : ∃ K : RelSpace k, t ∈ s → n ≤ K.dim ∧ F K = t := by
    by_cases ht : t ∈ s
    · obtain ⟨K,hk⟩ := ht.2
      exact ⟨K,fun _ => hk⟩
    · exact ⟨RelSpace.origin k,fun h => (ht h).elim⟩
  choose f hf using ex
  have ht : Tendsto (fun t => F (f t)) (u:Filter ℝ) (𝓝 y) := by
    apply Tendsto.congr' _ (show Tendsto id (u:Filter ℝ) (𝓝 y) from hu.trans inf_le_left)
    exact e.mono fun t h => (hf t h).2.symm
  have heq := tendsto_nhds_unique (hF.limit f u) ht
  have hp : ∀ᶠ t in (u:Filter ℝ), 0 < (f t).dim := by
    by_cases hv : ∀ᶠ t in (u:Filter ℝ), (f t).dim = 0
    · have hc : Tendsto (fun t => F (f t)) (u:Filter ℝ) (𝓝 (F (RelSpace.universal k))) :=
        tendsto_const_nhds.congr' (hv.mono fun _ h0 => congrArg F (RelSpace.dim_zero _ h0).symm)
      obtain ⟨t,hs,h0⟩ := (e.and hv).exists
      exact (hs.1 (((hf t hs).2.symm.trans (congrArg F (RelSpace.dim_zero _ h0))).trans
        (tendsto_nhds_unique hc ht))).elim
    · have hne : ∀ᶠ t in (u:Filter ℝ), (f t).dim ≠ 0 :=
        Ultrafilter.compl_mem_iff_notMem.mpr hv
      exact hne.mono fun _ h => Nat.pos_of_ne_zero h
  obtain ⟨t,⟨hs,hd⟩,hle⟩ := ((e.and hp).and (RelSpace.eventual_subset f u)).exists
  have hne := ((hf t hs).2.trans_ne hs.1)
  exact ⟨_,f t,(hf t hs).1,hd,lt_of_le_of_ne hle
    (fun eq => hne ((congrArg F eq.symm).trans heq)),heq,hne⟩

end Smyth.Limits
