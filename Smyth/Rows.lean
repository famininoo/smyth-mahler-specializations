import Smyth.Separate

/-!
# Saturated Hermite normal form with two columns

We write a matrix as a list of its rows. The rank is required to equal
the number of rows. The gcd condition in the third branch includes all
integer multiples of the second row, as in Smyth's Proposition 15.
-/
noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth

abbrev Rows := List (ℤ × ℤ)

abbrev primitive (a b : ℤ) := a.natAbs.Coprime b.natAbs

def Standard (A : Rows) : Prop :=
  A = [] ∨
  (∃ a b : ℤ, A = [(a,b)] ∧ (0 < a ∨ a = 0 ∧ 0 < b) ∧ primitive a b) ∨
  (∃ a b c : ℤ, A = [(a,b),(0,c)] ∧ 0 < a ∧ 0 < c ∧ 0 ≤ b ∧ b < c ∧
    primitive 0 c ∧ ∀ u : ℤ, primitive a (b + u*c))

def rows : Form2 → Rows
  | .point => []
  | .horizontal => [(1,0)]
  | .vertical => [(0,1)]
  | .plane => [(1,0),(0,1)]
  | .line neg s => [(s.a,if neg then -(s.b:ℤ) else s.b)]

theorem rows_standard (i : Form2) : Standard (rows i) := by
  cases i with
  | point => exact Or.inl rfl
  | horizontal => exact Or.inr (Or.inl ⟨1,0,rfl,Or.inl (by decide),by decide⟩)
  | vertical => exact Or.inr (Or.inl ⟨0,1,rfl,Or.inr ⟨rfl,by decide⟩,by decide⟩)
  | plane =>
    exact Or.inr (Or.inr ⟨1,0,1,rfl,by decide,by decide,by decide,by decide,by decide,
      fun _ => by simp [primitive]⟩)
  | line neg s =>
    refine Or.inr (Or.inl ⟨s.a,if neg then -(s.b:ℤ) else s.b,rfl,Or.inl ?_,?_⟩)
    · exact_mod_cast s.ha
    · cases neg <;> simpa [primitive] using s.cop

lemma cop_zero {a : ℤ} (ha : 0 < a) (hc : primitive a 0) : a = 1 := by
  simp [primitive,Nat.Coprime] at hc
  omega

theorem standard_rows {A : Rows} (h : Standard A) : ∃ i, rows i = A := by
  rcases h with rfl|⟨a,b,rfl,ha,hc⟩|⟨a,b,c,rfl,ha,hc,hb,hbc,hg,hu⟩
  · exact ⟨.point,rfl⟩
  · rcases ha with ha|⟨rfl,hb⟩
    · rcases lt_trichotomy b 0 with h|rfl|h
      · let s : Slope := ⟨a.natAbs,b.natAbs,by omega,by omega,hc⟩
        refine ⟨.line true s,?_⟩
        simp only [rows,if_true,s]
        congr 3 <;> omega
      · rw [cop_zero ha hc]
        exact ⟨.horizontal,rfl⟩
      · let s : Slope := ⟨a.natAbs,b.natAbs,by omega,by omega,hc⟩
        refine ⟨.line false s,?_⟩
        simp only [rows,Bool.false_eq_true,if_false,s]
        congr 3 <;> omega
    · have e : b = 1 := cop_zero hb (Nat.Coprime.symm hc)
      subst b
      exact ⟨.vertical,rfl⟩
  · have ec : c = 1 := cop_zero hc (Nat.Coprime.symm hg)
    have eb : b = 0 := by omega
    have ea : a = 1 := cop_zero ha (by simpa [eb] using hu 0)
    subst a b c
    exact ⟨.plane,rfl⟩

/-- Normalized iterated logarithmic mean over one independent circle per row. -/
def logIntegral : Rows → (ℂ → ℂ → ℂ) → ℝ
  | [], f => Real.log ‖f 1 1‖
  | (a,b) :: A, f =>
    Real.circleAverage (fun z => logIntegral A (fun x y => f (z^a*x) (z^b*y))) 0 1

theorem rows_value (i : Form2) : logIntegral (rows i) F = measured i := by
  cases i <;> simp [rows,logIntegral,measured,atLine,lineValue,fullIntegral,avg,
    Real.circleAverage_const]

theorem all_forms : Set.InjOn (fun A => logIntegral A F) {A | Standard A} := by
  intro A ha B hb e
  obtain ⟨i,rfl⟩ := standard_rows ha
  obtain ⟨j,rfl⟩ := standard_rows hb
  exact congrArg rows (smyth_two ((rows_value i).symm.trans (e.trans (rows_value j))))

end Smyth
