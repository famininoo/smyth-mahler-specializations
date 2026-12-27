import Smyth.Arbitrary
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD

/-!
# Formulation using the gcd and the leftmost nonzero coordinate

For rows of length k this is the rank at most one portion of the question.
The zero row gives the same specialization as the empty matrix.
-/
noncomputable section
namespace Smyth.Many
variable {ι : Type} [Fintype ι]

def content (u : ι → ℤ) : ℕ := Finset.univ.gcd (fun i => (u i).natAbs)

lemma span_content (u : ι → ℤ) (s : Finset ι) :
    ∃ c : ι → ℤ, (∑ i, c i * u i) = ((s.gcd (fun i => (u i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert i s _ ih =>
    obtain ⟨c,hc⟩ := ih
    let g := s.gcd (fun j => (u j).natAbs)
    let a := Int.gcdA (u i) g
    let b := Int.gcdB (u i) g
    have he : ((Int.gcd (u i) g):ℤ) = u i * a + g * b := Int.gcd_eq_gcd_ab _ _
    have h : Int.gcd (u i) g = Nat.gcd (u i).natAbs g := by simp [Int.gcd]
    rw [h] at he
    refine ⟨fun j => (if j = i then a else 0) + b * c j,?_⟩
    rw [Finset.gcd_insert]
    change _ = (Nat.gcd (u i).natAbs g:ℤ)
    rw [he]
    simp_rw [add_mul, mul_assoc b, ite_mul,zero_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,hc]
    simp [g,mul_comm]

theorem primitive_iff (u : ι → ℤ) : Primitive u ↔ content u = 1 := by
  constructor
  · rintro ⟨c,hc⟩
    have hd : (content u : ℤ) ∣ 1 := by
      rw [← hc]
      apply Finset.dvd_sum
      intro i hi
      apply dvd_mul_of_dvd_right
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_natCast]
      exact Finset.gcd_dvd hi
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast hd)
  · intro h
    obtain ⟨c,hc⟩ := span_content u Finset.univ
    exact ⟨c,hc.trans (by change (content u:ℤ) = 1;rw [h];norm_num)⟩

def normalRow {k : ℕ} (u : Fin k → ℤ) : Prop :=
  u = 0 ∨ content u = 1 ∧ ∃ i, 0 < u i ∧ ∀ j < i, u j = 0

theorem normalRow_iff {k : ℕ} (u : Fin k → ℤ) : normalRow u ↔ Normal u := by
  rw [normalRow,Normal,primitive_iff]

/-- Every k admits one full-dimensional integer polynomial which separates
the rank-zero and all rank-one saturated Hermite forms. -/
theorem ranks_zero_one (k : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      Set.InjOn (rowMeasure P) {u | normalRow u} := by
  simpa only [normalRow_iff] using all_primitive_rows k

end Smyth.Many
