import Smyth.Limits.Derived

/-!
# The rank filtration on Mahler measures of monomial substitutions

The matrix rank is computed over ℤ as the rank of the image of its
column map. Equivalently it is the free rank of the quotient by the
relation lattice. Include every row count, including zero.
-/
noncomputable section
open Smyth.Many Smyth.Spec Filter
open scoped Classical Topology
namespace Smyth.Limits

variable {k r s : ℕ}

open RelSpace

abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℤ

def rank (A : MatrixAt k r) := Module.finrank ℤ (LinearMap.range (SHNF.act A))

lemma dim_rank (A : MatrixAt k r) : (ofMatrix A).dim = rank A :=
  (SHNF.act A).quotKerEquivRange.finrank_eq

def values (P : Poly k) (n : ℕ) : Set ℝ :=
  {y | ∃ r : ℕ, ∃ A : MatrixAt k r, n ≤ rank A ∧ matrixMeasure P A = y}

def readAt (P : Poly k) (K : RelSpace k) := matrixMeasure P K.chart

/-- Uniformity with respect to a finite test set of characters. -/
def Uniform (P : Poly k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset (V k), ∀ {r s} (A : MatrixAt k r) (B : MatrixAt k s),
    (∀ x ∈ S, Hit A x ↔ Hit B x) → |matrixMeasure P A - matrixMeasure P B| < ε

variable {P : Poly k}

theorem Uniform.equal (hu : Uniform P) {A : MatrixAt k r} {B : MatrixAt k s} (h : Same A B) :
    matrixMeasure P A = matrixMeasure P B := by
  by_contra hn
  obtain ⟨_,he⟩ := hu _ (abs_pos.mpr (sub_ne_zero.mpr hn))
  exact lt_irrefl _ (he A B (fun x _ => h x))

theorem Uniform.tests (hu : Uniform P) : ContinuousTests (readAt P) := by
  intro ε hε
  obtain ⟨S,hS⟩ := hu ε hε
  exact ⟨S,fun K L he => hS _ _ fun x hx =>
    (hit_chart K x).trans ((he x hx).trans (hit_chart L x).symm)⟩

theorem Uniform.image (hu : Uniform P) (n : ℕ) : values P n = stratum (readAt P) n := by
  ext y
  constructor
  · rintro ⟨r,A,h,rfl⟩
    exact ⟨ofMatrix A,by rwa [dim_rank],
      hu.equal (A:=(ofMatrix A).chart) (B:=A) (fun x => hit_chart _ x)⟩
  · rintro ⟨K,h,rfl⟩
    exact ⟨_,K.chart,by rwa [← dim_rank,chart_kernel],rfl⟩

/-- For any uniformly controlled polynomial a limit must occur at higher rank. -/
theorem Uniform.bound (hu : Uniform P) (n : ℕ) :
    derivedSet (values P n) ⊆ values P (max 2 (n+1)) := by
  rw [hu.image,hu.image];exact upper hu.tests _

theorem Uniform.top (hu : Uniform P) :
    values P k = {matrixMeasure P (matrix (LinearMap.id : V k →ₗ[ℤ] V k))} := by
  rw [hu.image,top_singleton]
  congr 1
  apply hu.equal (A:=(origin k).chart)
  intro x
  rw [hit_chart]
  change x = 0 ↔ SHNF.act (matrix LinearMap.id) x = 0
  rw [act_matrix];rfl

theorem uniform_data (u : Data (Fin k)) : Uniform u.P := by
  intro ε hε
  have hp := u.n_pos
  have hs : cost (Fin k) u.W < scale (Fin k) u.N :=
    (lt_of_le_of_lt (by omega) u.budget).trans_le (scale_ge _ _)
  have hp' : 0 < scale (Fin k) u.N := by omega
  let y := (cost (Fin k) u.W:ℝ) / scale (Fin k) u.N
  have hy : y < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hs)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hy
  have hnt : y^(n+1) < ε :=
    (pow_le_pow_of_le_one (by unfold y;positivity) hy.le (Nat.le_succ n)).trans_lt hn
  let S := Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(2*(n+1) : ℤ)) (2*(n+1)))
  refine ⟨S,?_⟩
  intro r s A B he
  have h (x : V k) (hx : len x ≤ 2*(n+1)) : Hit A x ↔ Hit B x := by
    apply he
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := (len_coord x i).trans hx
    rw [Finset.mem_Icc]
    omega
  have hi : Initial A B (n+1) := fun x hd =>
    le_of_not_gt (fun ht => hd (h x (by omega)))
  have hc : Changes A B (n+1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx => (mem_changes.mp hx).2 (h x (mem_changes.mp hx).1))
  have hb := u.error (by omega) hi
  rw [hc,total] at hb
  simp only [Finset.sum_empty,Finset.sum_const_zero,add_zero] at hb
  refine lt_of_le_of_lt ?_ hnt
  unfold y
  rw [div_pow,le_div_iff₀ (by positivity),scale,Nat.cast_pow,←pow_mul]
  exact hb

theorem decreasing_data (u : Data (Fin k)) : StrictAnti (readAt u.P) := by
  intro K L h
  apply u.decreasing
  · intro x hx
    rw [hit_chart] at hx ⊢
    exact h.le hx
  · intro he
    exact h.ne (RelSpace.ext (fun x => (hit_chart K x).symm.trans
      ((he x).trans (hit_chart L x))))

end Smyth.Limits
