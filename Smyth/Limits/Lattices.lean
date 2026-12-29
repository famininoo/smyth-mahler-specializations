import Smyth.Local.Unique
import Smyth.Spectral.Compare
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Integer relation lattices and dimension

Every saturated subgroup of ℤᵏ is the relation kernel of a monomial
specialization. Represent it by coordinates of the free integral quotient.
-/
noncomputable section
open Smyth.Many Smyth.Spec Filter
open scoped Classical Topology
namespace Smyth.Limits

variable {k r s : ℕ}

abbrev V (k : ℕ) := Fin k → ℤ
abbrev MatrixAt (k r : ℕ) := Columns (Fin r) (Fin k)

/-- A saturated lattice of integer relations. -/
abbrev RelSpace (k : ℕ) := {K : Submodule ℤ (V k) //
  ∀ a : ℤ, a ≠ 0 → ∀ x : V k, a • x ∈ K → x ∈ K}

namespace RelSpace



@[ext] lemma ext {K L : RelSpace k} (h : ∀ x, x ∈ K.val ↔ x ∈ L.val) : K = L :=
  Subtype.ext (Submodule.ext h)

def ofMatrix (A : MatrixAt k r) : RelSpace k :=
  ⟨LinearMap.ker (SHNF.act A),fun _ ha x hx => (hit_smul (A:=A) (x:=x) ha).mp hx⟩

lemma mem_iff (A : MatrixAt k r) (x : V k) : x ∈ (ofMatrix A).val ↔ Hit A x := Iff.rfl

abbrev Space (K : RelSpace k) := V k ⧸ K.val

instance free (K : RelSpace k) : Module.Free ℤ K.Space := by
  have ht : Module.IsTorsionFree ℤ K.Space := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a y h
    by_cases ha : a = 0
    · exact Or.inl ha
    obtain ⟨x,rfl⟩ := K.val.mkQ_surjective y
    rw [← map_smul] at h
    exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr
      (K.property a ha x ((Submodule.Quotient.mk_eq_zero _).mp h)))
  infer_instance

def dim (K : RelSpace k) : ℕ := Module.finrank ℤ K.Space

def project (K : RelSpace k) : V k →ₗ[ℤ] V K.dim :=
  (Module.finBasis ℤ K.Space).equivFun.toLinearMap.comp K.val.mkQ

lemma project_onto (K : RelSpace k) : Function.Surjective K.project :=
  (Module.finBasis ℤ K.Space).equivFun.surjective.comp K.val.mkQ_surjective

lemma project_zero (K : RelSpace k) (x) : K.project x = 0 ↔ x ∈ K.val := by
  change (Module.finBasis ℤ K.Space).equivFun (K.val.mkQ x) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero _

def matrix (f : V k →ₗ[ℤ] V r) : MatrixAt k r := fun i => f (Pi.single i 1)

lemma act_matrix (f : V k →ₗ[ℤ] V r) : SHNF.act (matrix f) = f := by
  apply LinearMap.ext
  intro x
  change (∑ i, x i • f (Pi.single i 1)) = f x
  simp_rw [← map_smul,← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

def chart (K : RelSpace k) : MatrixAt k K.dim := matrix K.project

theorem hit_chart (K : RelSpace k) (x) : Hit K.chart x ↔ x ∈ K.val := by
  change SHNF.act (matrix K.project) x = 0 ↔ _
  rw [act_matrix,project_zero]

@[simp] lemma chart_kernel (K : RelSpace k) : ofMatrix K.chart = K :=
  ext (hit_chart K)

lemma dim_surj (f : V k →ₗ[ℤ] V r) (hf : Function.Surjective f) :
    (ofMatrix (matrix f)).dim = r := by
  change Module.finrank ℤ (V k ⧸ LinearMap.ker (SHNF.act (matrix f))) = _
  rw [act_matrix, (f.quotKerEquivOfSurjective hf).finrank_eq]
  simp [V]

lemma dim_le (K : RelSpace k) : K.dim ≤ k := by
  have h := LinearMap.finrank_le_finrank_of_surjective K.val.mkQ_surjective
  simpa [dim,Space,V] using h

theorem strict {K L : RelSpace k} (h : K < L) : L.dim < K.dim := by
  have hh : K.val ≤ LinearMap.ker L.val.mkQ :=
    fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (h.le hx)
  let g : K.Space →ₗ[ℤ] L.Space := K.val.liftQ L.val.mkQ hh
  have he (x) : g (K.val.mkQ x) = L.val.mkQ x := rfl
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := L.val.mkQ_surjective y
    exact ⟨_,he x⟩
  by_contra! hn
  have hi := (OrzechProperty.bijective_of_surjective_of_finrank_le g hs hn).1
  apply h.not_ge
  change L.val ≤ K.val
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change K.val.mkQ x = _
  apply hi
  rw [he,map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

def universal (k : ℕ) : RelSpace k := ⟨⊤,fun _ _ _ _ => trivial⟩
def origin (k : ℕ) : RelSpace k := ⟨⊥,by
  intro a ha x h
  exact (smul_eq_zero.mp (show a • x = 0 from h)).resolve_left ha⟩

lemma dim_zero (K : RelSpace k) (h : K.dim = 0) : K = universal k := by
  by_contra hn
  have ht := strict (lt_of_le_of_ne (show K ≤ universal k from le_top (α:=Submodule ℤ (V k))) hn)
  omega

lemma max_dim (K : RelSpace k) (h : k ≤ K.dim) : K = origin k := by
  by_contra hn
  have ht := strict (lt_of_le_of_ne (show origin k ≤ K from bot_le (α:=Submodule ℤ (V k)))
    (Ne.symm hn))
  have := (origin k).dim_le
  omega

lemma origin_dim (k : ℕ) : (origin k).dim = k := by
  have e : ofMatrix (matrix (LinearMap.id : V k →ₗ[ℤ] V k)) = origin k := by
    apply ext
    intro x
    change SHNF.act (matrix LinearMap.id) x = 0 ↔ x = 0
    rw [act_matrix];rfl
  rw [← e]
  exact dim_surj _ Function.surjective_id

end RelSpace
end Smyth.Limits
