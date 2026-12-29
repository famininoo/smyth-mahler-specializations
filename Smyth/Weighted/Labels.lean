import Smyth.Weighted.Degree

/-! One prime per signed coordinate of each component. -/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec.Family
variable {J : Type} {ν : J → Type} [∀ j, Fintype (ν j)]

abbrev Tag (ν : J → Type) := Labels (Σ j, ν j)
abbrev Event (ν : J → Type) := Σ j, Vec (ν j)

def part (p : Tag ν) (j : J) : Labels (ν j) where
  toFun := fun z => p (z.map (fun a => (⟨j,a.1⟩,a.2)))
  inj' := by
    intro a b he
    have h := p.injective he
    cases a <;> cases b <;> simp_all
    exact Prod.ext h.1 h.2

def word (p : Tag ν) (x : Event ν) := code (part p x.1) x.2
def degree (m : J → ℕ) (x : Event ν) := stretch (m x.1) x.2

lemma word_pos (p : Tag ν) (x : Event ν) : 0 < word p x := code_pos _ _

lemma zero_factor {ι : Type} [Fintype ι] (p : Labels ι) (x : Vec ι) (r : ℕ)
    (h : ∀ i e, prime p i e ≠ r) : (code p x).factorization r = 0 := by
  unfold code
  rw [Nat.factorization_prod (fun i _ => (pow_pos (prime_pos _ _ _) _).ne'),
    Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro i _
  have hp : Nat.Prime (prime p i (negBit (x i))) := (p _).property
  rw [hp.factorization_pow,Finsupp.single_apply,if_neg (h _ _)]

lemma part_ne (p : Tag ν) {j l : J} (hjl : j ≠ l) {x : Vec (ν j)} (hx : x ≠ 0)
    (y : Vec (ν l)) : code (part p j) x ≠ code (part p l) y := by
  obtain ⟨i,hi⟩ := some_coord hx
  let r := prime (part p j) i (negBit (x i))
  have hp : Nat.Prime r := ((part p j) _).property
  have hd : r ∣ code (part p j) x := by
    apply dvd_trans _ (dvd_prod_of_mem _ (mem_univ i))
    exact dvd_pow_self _ (Int.natAbs_ne_zero.mpr hi)
  have h₁ := hp.factorization_pos_of_dvd (code_pos _ _).ne' hd
  have h₂ := zero_factor (part p l) y r (by
    intro a e he
    have h : (some ((⟨l,a⟩ : Σ j, ν j),e)) =
        some ((⟨j,i⟩ : Σ j, ν j),negBit (x i)) := p.injective (Subtype.ext he)
    exact hjl (congrArg (fun t => t.1.1) (Option.some.inj h)).symm)
  intro he
  rw [he,h₂] at h₁
  omega

lemma unique {K N : ℕ} {p : Tag ν} {m : J → ℕ}
    (hp : (p none).val ∣ N) (hn : 0 < N)
    {x y : Event ν} (hx : x.2 ≠ 0)
    (h : base (degree m) (word p) K N x = base (degree m) (word p) K N y) : x = y := by
  have hN := (p none).property.factorization_pos_of_dvd hn.ne' hp
  have f (x : Event ν) (a : ℕ) :
      (word p x * N^a).factorization (p none).val =
        a * N.factorization (p none).val := by
    rw [Nat.factorization_mul (word_pos _ _).ne' (pow_pos hn a).ne',
      Finsupp.add_apply,Nat.factorization_pow]
    have e : (word p x).factorization (p none).val = 0 := by
      change (code (part p x.1) x.2).factorization (part p x.1 none).val = _
      rw [code_factors]
      simp
    simp [e]
  unfold base at h
  have e : word p x * N^(D K * degree m y) = word p y * N^(D K * degree m x) := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp h
  have hm := congrArg (fun z : ℕ => z.factorization (p none).val) e
  rw [f,f] at hm
  have he := Nat.eq_of_mul_eq_mul_right hN hm
  rw [he] at e
  have hxy := Nat.eq_of_mul_eq_mul_right (pow_pos hn _) e
  rcases x with ⟨j,x⟩
  rcases y with ⟨l,y⟩
  have hjl : j = l := by
    by_contra hne
    exact part_ne p hne hx y hxy
  subst l
  have h₀ : x = y := code_injective (part p j) hxy
  rw [h₀]

end Smyth.Spec.Family
