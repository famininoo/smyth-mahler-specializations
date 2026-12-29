import Smyth.Length.Positive

/-! # Nested accumulation from positive integer relations -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def Rich (K : RelSpace k) := ∃ v ∈ K.val, ∀ i, 0 < v i

lemma rich_mono {K L : RelSpace k} (h : K ≤ L) (hk : Rich K) : Rich L := by
  obtain ⟨v,hv,hpos⟩ := hk
  exact ⟨v,h hv,hpos⟩

lemma gain {K L : RelSpace k} (h : K < L) (hl : Rich L) :
    ∃ v : V k, (∀ i, 0 ≤ v i) ∧ v ∉ K.val ∧ v ∈ L.val := by
  obtain ⟨w,hw,hpos⟩ := hl
  by_cases hk : w ∈ K.val
  · obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
      (show ¬(L.val : Set (V k)) ⊆ K.val from h.not_ge)
    let c : ℤ := len x
    refine ⟨x + c • w,?_,?_,L.val.add_mem hx (L.val.smul_mem c hw)⟩
    · intro i
      have hh : (x i).natAbs ≤ len x := len_coord _ _
      have he : c ≤ c * w i := le_mul_of_one_le_right (by unfold c;omega)
        (by have := hpos i;omega)
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      unfold c at *
      omega
    · intro e
      exact hx' (by simpa using K.val.sub_mem e (K.val.smul_mem c hk))
  exact ⟨w,fun i => (hpos i).le,hk,hw⟩

theorem smaller (hk : 0 < k) {K L : RelSpace k} (h : K < L) (hl : Rich L)
    (hd : 0 < L.dim) : readAt (form k) L < readAt (form k) K := by
  obtain ⟨v,hv,hn,hm⟩ := gain h hl
  have hsub (x) : Hit K.chart x → Hit L.chart x := by
    rw [hit_chart,hit_chart];exact fun h₀ => h.le h₀
  have h₁ := strict_coeff hk hsub hv (mt (hit_chart K v).mp hn) ((hit_chart L v).mpr hm)
  apply sub_pos.mp
  exact (sub_pos.mpr h₁).trans_le (compare hk hsub (proper_chart K (hd.trans (strict h)))
      (proper_chart L hd) (len v))

abbrev layer (k j : ℕ) := derivedSet^[j] (genuine (form k) 0)

theorem rich_depth (hk : 0 < k) {K : RelSpace k} (hp : Rich K) (j : ℕ) (hd : j < K.dim) :
    readAt (form k) K ∈ layer k j := by
  induction j generalizing K with
  | zero =>
    exact ⟨K.dim,K.chart,proper_chart _ hd,Nat.zero_le _,rfl⟩
  | succ j ih =>
    obtain ⟨f,hf,hx⟩ := approximants K (by omega)
    rw [layer,Function.iterate_succ_apply',mem_derivedSet,accPt_iff_nhds]
    intro U hU
    obtain ⟨n,hn⟩ := (((two_matrix (form k)).tests.converges hx).eventually hU).exists
    have h := hf n
    have hh := rich_mono h.1.le hp
    exact ⟨_,⟨hn,ih hh (by omega)⟩,(smaller hk h.1 hh (by omega)).ne⟩

def foldMap (n N : ℕ) : V (n+2) →ₗ[ℤ] V (n+1) where
  toFun x i := x i.succ - (N:ℤ) * x 0
  map_add' x y := by funext i;simp;ring
  map_smul' z x := by funext i;simp;ring

def edge (n N : ℕ) := ofMatrix (matrix (foldMap n N))

lemma edge_dim (n N : ℕ) : (edge n N).dim = n+1 := by
  apply dim_surj
  intro y
  refine ⟨Fin.cons 0 y,?_⟩
  funext i
  simp [foldMap]

lemma edge_rich (n N : ℕ) (hN : 0 < N) : Rich (edge n N) := by
  let v : V (n+2) := Fin.cons 1 (fun _ => (N:ℤ))
  refine ⟨v,?_,?_⟩
  · change SHNF.act (matrix (foldMap n N)) v = _
    rw [act_matrix]
    funext i
    simp [foldMap,v]
  intro i
  refine Fin.cases (by simp [v]) (fun j => ?_) i
  simp [v,hN]

lemma edge_converges (n : ℕ) (x : V (n+2)) :
    ∀ᶠ N in atTop, x ∈ (edge n N).val ↔ x ∈ (origin (n+2)).val := by
  let z : V (n+2) := Fin.cons (-x 0) (fun j => x j.succ)
  have he : z = 0 ↔ x = 0 := by
    constructor
    · intro h
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [z] using congrFun h 0
      · simpa [z] using congrFun h j.succ
    · intro h;funext i;refine Fin.cases ?_ (fun j => ?_) i <;> simp [z,h]
  filter_upwards [detects n z] with N hn
  have e : foldMap n N x = compress n N z := by
    funext i;simp [foldMap,compress,z,sub_eq_add_neg]
  change SHNF.act (matrix (foldMap n N)) x = 0 ↔ x = 0
  rw [act_matrix,e,hn,he]

theorem top_limit (n : ℕ) :
    Real.log ((n+2:ℕ):ℝ) ∈ layer (n+2) (n+1) := by
  have hk : 0 < n+2 := by omega
  rw [← top_value hk,layer,Function.iterate_succ_apply',mem_derivedSet,accPt_iff_nhds]
  intro U hU
  have h := ((two_matrix (form (n+2))).tests.converges (edge_converges n)).eventually hU
  obtain ⟨N,hN,hn⟩ := ((eventually_gt_atTop 0).and h).exists
  have hp := edge_rich n N hN
  have hl : origin (n+2) < edge n N := by
    refine lt_of_le_of_ne (show origin (n+2) ≤ edge n N from bot_le (α:=Submodule ℤ (V (n+2)))) ?_
    intro e
    have he := congrArg dim e
    rw [edge_dim,origin_dim] at he
    omega
  exact ⟨_,⟨hn,rich_depth hk hp n (by rw [edge_dim];omega)⟩,
    (smaller hk hl hp (by rw [edge_dim];omega)).ne⟩

theorem linear_height (k : ℕ) (hk : 2 ≤ k) :
    layer k (k-1) = {Real.log k} ∧ layer k k = ∅ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨?_,genuine_height _ (by omega)⟩
  rw [show n+2-1=n+1 by omega]
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (top_limit n))
  have h := (genuine_upper (form (n+2)) n).trans (genuine_subset _ _)
  rw [(two_matrix _).image (n+2),top_singleton,top_value (by omega)] at h
  exact h

end Smyth.Length
