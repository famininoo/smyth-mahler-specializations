import Smyth.Disjoint

/-!
# Checking the Hermite and saturation conditions

For a form with disjoint row supports, a unit coefficient of any one row
suffices to guarantee that the resulting integral combination is primitive.
Every family of entries above a pivot is identically zero.
-/
noncomputable section
namespace Smyth.Many
variable {r k : ℕ} {A : Columns (Fin r) (Fin k)}

def combineRows (A : Columns (Fin r) (Fin k)) (c : Fin r → ℤ) (i : Fin k) :=
  ∑ j, c j * A i j

lemma single_column (h : separateSupport A) (c : Fin r → ℤ) {i : Fin k} {j : Fin r}
    (hj : A i j ≠ 0) :
    combineRows A c i = c j * A i j := by
  apply Finset.sum_eq_single j
  · intro a _ hne
    rw [show A i a = 0 from Classical.byContradiction (fun he => hne (h i a j he hj)),mul_zero]
  · simp

theorem saturated (h : DisjointForm A) (c : Fin r → ℤ) {i : Fin r} (hc : c i = 1) :
    content (combineRows A c) = 1 := by
  obtain ⟨w,hw⟩ := (primitive_iff _).mpr (h.2.1 i)
  apply (primitive_iff _).mp
  refine ⟨fun j => if A j i = 0 then 0 else w j,?_⟩
  refine (Finset.sum_congr rfl ?_).trans hw
  intro j _
  by_cases he : A j i = 0
  · simp [he,row]
  · simp only [if_neg he,single_column h.1 c he,hc,one_mul,row]

theorem hermite (h : DisjointForm A) :
    ∃ a : Fin r → Fin k, Pivot A a ∧ ∀ i j, j ≠ i → A (a i) j = 0 := by
  obtain ⟨hs,_,a,ha⟩ := h
  exact ⟨a,ha,fun i j hne => Classical.byContradiction
    (fun he => hne (hs _ _ _ he (ha.2 i).1.ne'))⟩

theorem fullRowRank (h : DisjointForm A) (c : Fin r → ℤ) (hc : combineRows A c = 0) :
    c = 0 := by
  obtain ⟨a,ha,_⟩ := hermite h
  ext i
  have he : c i * A (a i) i = 0 := by
    rw [← single_column h.1 c (ha.2 i).1.ne',hc];rfl
  exact (mul_eq_zero.mp he).resolve_right (ha.2 i).1.ne'

/-- The polynomial using only pairs has genuine collisions in three
variables. The rows of the rectangle are (1,0,1), (0,1,1). -/
def rectangle : Columns (Fin 2) (Fin 3) :=
  fun i j => if i = 2 ∨ i.val = j.val then 1 else 0

def identity3 : Columns (Fin 3) (Fin 3) :=
  fun i j => if i = j then 1 else 0

theorem example_equations : Equations rectangle identity3 := by
  intro i j a b
  fin_cases i <;> fin_cases j <;>
    simp [Rel,rectangle,identity3,Fin.forall_fin_succ] <;> omega

theorem example_collision (p : Test (Fin 3) ↪ Nat.Primes) :
    matrixMeasure (productPoly p) rectangle = matrixMeasure (productPoly p) identity3 :=
  (equations_iff p _ _).mpr example_equations

end Smyth.Many
