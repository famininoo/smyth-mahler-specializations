import Smyth.Weighted.Labels
import Smyth.Weighted.Approx

/-!
Several weighted coordinate projections can be read simultaneously.
Their exponents use the same scale schedule and their signed-coordinate
primes are disjoint.
-/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec.Family

variable {J κ ρ : Type} [Fintype J] {ν : J → Type} [∀ j, Fintype (ν j)]
  {p : Tag ν} {K W N n : ℕ} {m : J → ℕ}

abbrev Maps (ν : J → Type) (κ : Type) := ∀ j, Columns κ (ν j)

def events (A : Maps ν κ) (B : Maps ν ρ) (m : J → ℕ) (n : ℕ) : Finset (Event ν) :=
  univ.sigma (fun j => trim (A j) (B j) (m j) n)
def signCount (A : Maps ν κ) (B : Maps ν ρ) (m : J → ℕ) (x : Event ν) : ℤ :=
  numer (A x.1) (B x.1) (m x.1) x.2
def budget (ν : J → Type) [∀ j, Fintype (ν j)] (K W : ℕ) : ℕ :=
  (∑ j, scaledCost (ν j) K W) + (∑ j, shortCost (ν j) K W) + 1
def result [Fintype κ] (A : Maps ν κ) (p : Tag ν) (m : J → ℕ) (K N : ℕ) :=
  ∑ j, matrixMeasure (poly (part p j) K (N^m j)) (A j)

lemma mass_cost (f : J → ℕ) (hn : 0 < n) :
    ∑ j, (f j:ℝ)^n ≤ (↑(∑ j,f j):ℝ)^n := by
  suffices ∀ s : Finset J, ∑ j ∈ s, (f j:ℝ)^n ≤ (↑(∑ j ∈ s,f j):ℝ)^n from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hn.ne']
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,Nat.cast_add]
    exact (add_le_add le_rfl ih).trans (plus_pow (by positivity) (by positivity) hn)

variable {A : Maps ν κ} {B : Maps ν ρ}

lemma event_card (A : Maps ν κ) (B : Maps ν ρ) (m : J → ℕ) (n : ℕ) :
    (events A B m n).card = ∑ j, (trim (A j) (B j) (m j) n).card := by
  rw [events,card_sigma]

lemma event_cost (hc : (events A B m n).card ≤ K)
    (hm : ∀ j, 0 < m j) (hn : 0 < n) (h : ∀ j, Controls (part p j) K W) :
    ∑ t ∈ range (T K), ∑ x ∈ events A B m n,
      |mass (degree m) (word p) (signCount A B m) x t| ≤
      (budget ν K W:ℝ)^n := by
  unfold events
  simp_rw [sum_sigma]
  rw [sum_comm]
  have h₀ (j) : (trim (A j) (B j) (m j) n).card ≤ K := by
    rw [event_card] at hc
    exact (single_le_sum (f:=fun u => (trim (A u) (B u) (m u) n).card)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hc
  have hf := mass_cost (fun j => shortCost (ν j) K W) hn
  refine le_trans (sum_le_sum ?_) (hf.trans (pow_le_pow_left₀ (by positivity) ?_ n))
  · intro j _
    simpa only [mass, degree, word, signCount] using scaled_mass_bound (hm j) hn (h j) (h₀ j)
  · unfold budget
    exact_mod_cast (Nat.le_add_left (∑ j,shortCost (ν j) K W)
      (∑ j, scaledCost (ν j) K W)).trans (Nat.le_succ _)

lemma total_expand (A : Maps ν κ) (B : Maps ν ρ) (p : Tag ν) (m : J → ℕ) (K N n : ℕ) :
    total (events A B m n) (degree m) (word p) (signCount A B m) K N =
    ∑ j, total (trim (A j) (B j) (m j) n) (stretch (m j)) (code (part p j))
      (numer (A j) (B j) (m j)) K N := by
  unfold total events
  simp_rw [sum_sigma]
  rw [sum_comm]
  rfl

variable [Fintype κ] [Fintype ρ]

lemma total_estimate (h : ∀ j, Controls (part p j) K W) (hN : 2*W ≤ N)
    (hm : ∀ j, 0 < m j) (hn : 0 < n) (A : Maps ν κ) (B : Maps ν ρ) :
    |result A p m K N - result B p m K N +
      total (events A B m n) (degree m) (word p) (signCount A B m) K N| *
      (N:ℝ)^(2*Q K*n) ≤ (↑(∑ j,scaledCost (ν j) K W):ℝ)^n := by
  rw [total_expand,result,result,←sum_sub_distrib,←sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity))
  rw [sum_mul]
  exact (sum_le_sum (fun j _ => scaled_bound (h j) hN (hm j) hn (A j) (B j))).trans
    (mass_cost (fun j => scaledCost (ν j) K W) hn)

theorem gap (h : ∀ j, Controls (part p j) K W) (hN : 2*W ≤ N)
    (hg : ceiling K (budget ν K W) < N) (hd : (p none).val ∣ N)
    (hm : ∀ j, 0 < m j) (hn : 0 < n)
    (hi : ∀ j, Threshold (A j) (B j) (m j) n)
    (hc : (events A B m n).card ≤ K)
    {u : J} {v : Vec (ν u)} (hv : Different (A u) (B u) v) (he : m u * len v = n) :
    1 < |result A p m K N - result B p m K N| * (N:ℝ)^(2*Q K*n) := by
  by_contra! hb
  have hp : 0 < N := by omega
  have hmem {x : Event ν} (hx : x ∈ events A B m n) :
      m x.1 * len x.2 ≤ 2*n ∧ Different (A x.1) (B x.1) x.2 :=
    (mem_trim (hm x.1)).mp (mem_sigma.mp hx).2
  have hin : Set.InjOn (base (degree m) (word p) K N) ↑(events A B m n) := by
    intro x hx y _ e
    apply unique hd hp _ e
    intro he
    have h₁ := (hmem hx).2
    simp [Different,he] at h₁
  have ht : |total (events A B m n) (degree m) (word p) (signCount A B m) K N| *
      (N:ℝ)^(2*Q K*n) ≤ (budget ν K W:ℝ)^n := by
    let z := total (events A B m n) (degree m) (word p) (signCount A B m) K N
    let y := result A p m K N - result B p m K N
    have hl : |z| ≤ |y+z| + |y| := by simpa using abs_sub (y+z) y
    apply le_trans (mul_le_mul_of_nonneg_right hl (by positivity))
    rw [add_mul]
    apply le_trans (add_le_add (total_estimate h hN hm hn A B) hb)
    have hh := plus_pow (u:=(↑(∑ j,scaledCost (ν j) K W):ℝ)) (v:=1)
      (by positivity) (by norm_num) hn
    rw [one_pow] at hh
    apply le_trans hh
    apply pow_le_pow_left₀ (by positivity)
    unfold budget
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  have h₀ : (⟨u,v⟩ : Event ν) ∈ events A B m n := mem_sigma.mpr
    ⟨mem_univ _, (mem_trim (hm u)).mpr ⟨by change m u * len v ≤ 2*n;omega,hv⟩⟩
  have hy := decode hn hc (fun x hx => hi _ _ (hmem hx).2) (fun x hx => (hmem hx).1)
    hg (event_cost hc hm hn h) ht hin h₀ he (word_pos _ _)
  exact numer_ne (hm u) (mem_sigma.mp h₀).2 hy

end Smyth.Spec.Family
