import Smyth.Recover
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Prod

/-! # All signed coordinate pairs, with a distinct prime for each test. -/
noncomputable section
open Polynomial
namespace Smyth
namespace Many


abbrev Test (ι : Type) := ι × ι × Bool

variable {ι : Type}

def signal (u : ι → ℤ) (t : Test ι) : ℚ :=
  share t.2.2 (u t.1) (u t.2.1)

def first (u : ι → ℤ) (t : Test ι) : ℤ := u t.1
def second (u : ι → ℤ) (t : Test ι) : ℤ := if t.2.2 then -(u t.2.1) else u t.2.1

def term (p : Test ι → Nat.Primes) (u : ι → ℤ) (t : Test ι) : ℝ :=
  measuredFactor (p t).val (first u t) (second u t)

lemma rate_prod {α : Type} {p : ℕ} [Fact p.Prime] (s : Finset α)
    (f : α → ℝ) (v : α → ℚ) (h : ∀ i, Rate p (f i) (v i)) :
    Rate p (∏ i ∈ s, f i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa using Rate.nat (by decide : 0 < 1) p
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i).mul ih

variable [Fintype ι]

def encoded (p : Test ι → Nat.Primes) (u : ι → ℤ) : ℝ := ∏ t, term p u t

lemma marker (p : Test ι → Nat.Primes) (hp : Function.Injective p) (u : ι → ℤ)
    (t : Test ι) :
    ∃ n : ℕ, Rate (p t).val (encoded p u) (n + signal u t) := by
  classical
  have : Fact (p t).val.Prime := ⟨(p t).property⟩
  have h (i : Test ι) : ∃ n : ℕ, Rate (p t).val (term p u i)
      (n + if (p i).val = (p t).val then signal u i else 0) :=
    detect (p i).property (p t).property (first u i) (second u i)
  choose n hn using h
  have hr := rate_prod Finset.univ _ _ hn
  have e (i : Test ι) : (p i).val = (p t).val ↔ i = t :=
    ⟨fun he => hp (Subtype.ext he),fun he => by rw [he]⟩
  refine ⟨∑ i, n i,?_⟩
  simpa only [encoded,Finset.sum_add_distrib,e,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Nat.cast_sum] using hr

theorem read_all {p : Test ι → Nat.Primes} (hp : Function.Injective p)
    {u v : ι → ℤ} (he : encoded p u = encoded p v) : EqualTests u v := by
  intro i j b
  let t := (i,j,b)
  have : Fact (p t).val.Prime := ⟨(p t).property⟩
  obtain ⟨m,hm⟩ := marker p hp u t
  obtain ⟨n,hn⟩ := marker p hp v t
  rw [he] at hm
  exact (split_rate (weight_bounds _ _) (weight_bounds _ _) (hm.unique hn)).2

theorem separate_rows [LinearOrder ι] {p : Test ι → Nat.Primes} (hp : Function.Injective p)
    {u v : ι → ℤ} (hu : Normal u) (hv : Normal v) (he : encoded p u = encoded p v) :
    u = v :=
  (read_all hp he).rows_eq hu hv

end Many
end Smyth
