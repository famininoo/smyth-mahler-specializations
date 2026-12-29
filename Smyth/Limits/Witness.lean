import Smyth.Limits.Proper

/-!
# Detecting true limits by integral rank-one directions

The exceptional interactions among all row counts can be tested by
one-row specializations. The test is local to one fixed higher-rank
image and only retains finitely many prescribed integer relations and
nonrelations at a time.
-/
noncomputable section
open Smyth.Many Smyth.Spec Filter
open scoped Classical Topology
namespace Smyth.Limits

variable {k r s : ℕ}

open RelSpace

variable {F : RelSpace k → ℝ}

def Matches (K L : RelSpace k) (s : Finset (V k)) :=
  ∀ x ∈ s, x ∈ K.val ↔ x ∈ L.val

theorem direction (hF : ContinuousTests F) {K : RelSpace k} (hd : 0 < K.dim)
    {U : Set ℝ} (hu : IsOpen U) (hy : F K ∈ U) (s : Finset (V k)) :
    ∃ L : RelSpace k, L.dim = 1 ∧ K ≤ L ∧ Matches L K s ∧ F L ∈ U := by
  by_cases h : 2 ≤ K.dim
  · obtain ⟨f,hf,hx⟩ := approximants K h
    have hU : ∀ᶠ n in atTop, F (f n) ∈ U :=
      (hF.converges hx).eventually (hu.mem_nhds hy)
    have ht : ∀ᶠ n in atTop, Matches (f n) K s :=
      (eventually_all_finset s).mpr (fun x _ => hx x)
    obtain ⟨n,h1,h2⟩ := (hU.and ht).exists
    obtain ⟨hle,hdim⟩ := hf n
    have hh : 0 < (f n).dim := by omega
    obtain ⟨L,hL,hk,hm,hv⟩ := direction hF hh hu h1 s
    exact ⟨L,hL,hle.le.trans hk,fun x hx => (hm x hx).trans (h2 x hx),hv⟩
  exact ⟨K,by omega,le_rfl,fun _ _ => Iff.rfl,hy⟩
termination_by K.dim
decreasing_by omega

def Nearby (F : RelSpace k → ℝ) (K : RelSpace k) : Prop :=
  ∀ S : Finset (V k), ∃ L : RelSpace k,
    L.dim = 1 ∧ K < L ∧ Matches L K S ∧ F L ≠ F K ∧ F L ≠ 0

lemma near_limit (hF : ContinuousTests F) {y : ℝ}
    (h : y ∈ derivedSet (stratum F 0)) :
    ∃ K : RelSpace k, 2 ≤ K.dim ∧ F K = y ∧ Nearby F K := by
  let s := {t | t ≠ y ∧ t ∈ stratum F 0}
  have hf : ∃ᶠ t in 𝓝 y, t ∈ s := accPt_iff_frequently.mp h
  have hn : NeBot (𝓝 y ⊓ 𝓟 s) := frequently_mem_iff_neBot.mp hf
  obtain ⟨u,hu⟩ := exists_ultrafilter_le (𝓝 y ⊓ 𝓟 s)
  have e : ∀ᶠ t in (u:Filter ℝ), t ∈ s := le_principal_iff.mp (hu.trans inf_le_right)
  have ex (t : ℝ) : ∃ K : RelSpace k, t ∈ s → F K = t := by
    by_cases ht : t ∈ s
    · obtain ⟨K,_,hk⟩ := ht.2
      exact ⟨K,fun _ => hk⟩
    · exact ⟨origin k,fun h => (ht h).elim⟩
  choose f hf using ex
  have hty : Tendsto id (u:Filter ℝ) (𝓝 y) := hu.trans inf_le_left
  have ht' : Tendsto (fun t => F (f t)) (u:Filter ℝ) (𝓝 y) :=
    hty.congr' (e.mono fun t h => (hf t h).symm)
  let K := RelSpace.limit f u
  have heq : F K = y := tendsto_nhds_unique (hF.limit f u) ht'
  have avoid (z : ℝ) : ∀ᶠ t in (u:Filter ℝ), t ≠ z := by
    by_cases hz : y = z
    · rw [← hz];exact e.mono fun _ h => h.1
    · exact hty.eventually (isOpen_ne.mem_nhds hz)
  have hn : Nearby F K := by
    intro S
    have hS : ∀ᶠ t in (u:Filter ℝ), Matches (f t) K S :=
      (eventually_all_finset S).mpr fun x _ => pointwise f u x
    obtain ⟨t,⟨⟨⟨hh,h0⟩,ht⟩,hs⟩,hb⟩ :=
      ((((e.and (avoid 0)).and (avoid (F (universal k)))).and hS).and (eventual_subset f u)).exists
    have hd : 0 < (f t).dim := Nat.pos_of_ne_zero fun he =>
      ht ((hf t hh).symm.trans (congrArg F (dim_zero _ he)))
    have hw : F (f t) ∈ ({y}ᶜ ∩ {0}ᶜ : Set ℝ) := by rw [hf t hh];exact ⟨hh.1,h0⟩
    obtain ⟨L,hl,hle,hc,hny,hnz⟩ :=
      direction hF hd (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl) hw S
    have hv : F L ≠ F K := fun ht => hny (ht.trans heq)
    exact ⟨L,hl,lt_of_le_of_ne (hb.trans hle) (fun h => hv (congrArg F h.symm)),
      fun x hx => (hc x hx).trans (hs x hx),hv,hnz⟩
  obtain ⟨L,hL,hl,_⟩ := hn ∅
  exact ⟨K,by have := strict hl;omega,heq,hn⟩

end Smyth.Limits
