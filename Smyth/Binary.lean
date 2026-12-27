import Smyth.MatrixResult
import Smyth.Canonical

/-!
# Recovering the integral relations between any two columns

For a matrix with pairwise disjoint row supports, each row is the unique
primitive oriented representative of one class of parallel columns.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

variable {κ : Type} [Fintype κ]

variable {ι : Type} {ρ : Type} [Fintype ρ]

def Rel (A : Columns κ ι) (i j : ι) (a b : ℤ) :=
  ∀ r, a * A i r = b * A j r

lemma mul_ext {a b : ℤ} (h : ∀ x : U, a • x = b • x) : a = b := by
  by_contra ne
  have hu : ((1/2:ℝ):U) ≠ 0 := by
    intro h0
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h0
    rw [zsmul_eq_mul,mul_one] at hn
    have h1 : (0:ℤ) < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
    have h2 : n < (1:ℤ) := by exact_mod_cast (by linarith : (n:ℝ) < 1)
    omega
  obtain ⟨v,hv⟩ := divide (sub_ne_zero.mpr ne) ((1/2:ℝ):U)
  exact hu (by rw [← hv,sub_smul,h,sub_self])

lemma rel_iff (A : Columns κ ι) (i j : ι) (a b : ℤ) :
    Rel A i j a b ↔ ∀ z ∈ views A i j, a • z.1 = b • z.2 := by
  classical
  constructor
  · intro h z hz
    obtain ⟨x,rfl⟩ := hz
    simp only [pair,linear,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl (fun r _ => by rw [h r])
  · intro h r
    apply mul_ext
    intro x
    have hh := h (pair (A i) (A j) (Pi.single r x)) ⟨_,rfl⟩
    simpa only [pair,on_single,smul_smul] using hh

def Equations (A : Columns κ ι) (B : Columns ρ ι) :=
  ∀ i j a b, Rel A i j a b ↔ Rel B i j a b

theorem recover_relations [Fintype ι] {p : Test ι → Nat.Primes} (hp : Function.Injective p)
    {A : Columns κ ι} {B : Columns ρ ι}
    (h : matrixMeasure (productPoly p) A = matrixMeasure (productPoly p) B) :
    Equations A B := by
  intro i j a b
  rw [rel_iff,rel_iff,recover_views hp h]

def separateSupport (A : Columns κ ι) :=
  ∀ i r s, A i r ≠ 0 → A i s ≠ 0 → r = s

def row (A : Columns κ ι) (r : κ) : ι → ℤ := fun i => A i r

variable {A : Columns κ ι} {B : Columns ρ ι}

omit [Fintype κ] [Fintype ρ] in
lemma Equations.symm (h : Equations A B) : Equations B A :=
  fun i j a b => (h i j a b).symm

omit [Fintype κ] in
lemma Equations.nonzero (h : Equations A B) {i : ι} {r : κ} (hi : A i r ≠ 0) :
    ∃ s, B i s ≠ 0 := by
  by_contra! he
  have hk : Rel B i i 1 0 := by intro s; simp [he]
  exact hi (by simpa using (h i i 1 0).mpr hk r)

omit [Fintype κ] in
lemma related {i j : ι} {r : κ} (hs : separateSupport A)
    (hi : A i r ≠ 0) (hj : A j r ≠ 0) : Rel A i j (A j r) (A i r) := by
  intro s
  by_cases h : r = s
  · subst s; ring
  · rw [show A i s = 0 from Classical.byContradiction (fun e => h (hs i r s hi e)),
      show A j s = 0 from Classical.byContradiction (fun e => h (hs j r s hj e)),mul_zero,mul_zero]

omit [Fintype κ] [Fintype ρ] in
lemma match_rows {i : ι} {r : κ} {s : ρ} (h : Equations A B)
    (hu : separateSupport A) (hv : separateSupport B)
    (ha : A i r ≠ 0) (hb : B i s ≠ 0) (j : ι) :
    A i r * B j s = B i s * A j r := by
  by_cases k : A j r = 0
  · by_cases l : B j s = 0
    · rw [k,l,mul_zero,mul_zero]
    · have e := (h i j _ _).mpr (related hv hb l) r
      rw [mul_comm]
      exact e
  · have e := (h i j _ _).mp (related hu ha k) s
    rw [mul_comm (B i s)]
    exact e.symm

end Smyth.Many
