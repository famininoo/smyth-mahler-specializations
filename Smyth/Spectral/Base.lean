import Smyth.Spectral.Packing
import Smyth.Spectral.Decode

/-! Separate signed vectors by prime factorization, with an additional
reserved prime to read the common denominator exponent. -/
noncomputable section
open Finset
open scoped Classical
namespace Smyth.Spec

abbrev Labels (ι : Type) := Option (ι × Bool) ↪ Nat.Primes

variable {ι : Type} [Fintype ι] {K N : ℕ} {x y : Vec ι}

def labels (ι : Type) [Fintype ι] : Labels ι :=
  (Fintype.equivFin (Option (ι × Bool))).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding Nat.Primes))

def negBit (z : ℤ) := decide (z < 0)
def step (e : Bool) : ℤ := if e then -1 else 1
def prime (p : Labels ι) (i : ι) (e : Bool) : ℕ := (p (some (i,e))).val
def code (p : Labels ι) (x : Vec ι) : ℕ :=
  ∏ i, prime p i (negBit (x i)) ^ (x i).natAbs

omit [Fintype ι] in
lemma prime_pos (p : Labels ι) (i : ι) (e : Bool) : 0 < prime p i e :=
  (p (some (i,e))).property.pos

lemma code_pos (p : Labels ι) (x : Vec ι) : 0 < code p x :=
  prod_pos (fun _ _ => pow_pos (prime_pos _ _ _) _)

lemma code_factors (p : Labels ι) (x : Vec ι) (u : Option (ι × Bool)) :
    (code p x).factorization (p u).val =
      ∑ i, if some (i,negBit (x i)) = u then (x i).natAbs else 0 := by
  unfold code
  rw [Nat.factorization_prod (fun i _ => (pow_pos (prime_pos _ _ _) _).ne'),
    Finsupp.finsetSum_apply]
  refine sum_congr rfl (fun i _ => ?_)
  rw [prime,(p (some (i,negBit (x i)))).property.factorization_pow,Finsupp.single_apply]
  have he : (p (some (i,negBit (x i)))).val = (p u).val ↔ some (i,negBit (x i)) = u :=
    ⟨fun e => p.injective (Subtype.ext e),fun e => by rw [e]⟩
  simp only [he]

lemma code_injective (p : Labels ι) : Function.Injective (code p) := by
  have h (x : Vec ι) (i : ι) (e : Bool) :
      (code p x).factorization (prime p i e) =
        if negBit (x i) = e then (x i).natAbs else 0 := by
    rw [prime,code_factors,sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  intro x y he
  funext i
  have eq (e : Bool) := (h x i e).symm.trans ((congrArg
    (fun n => n.factorization (prime p i e)) he).trans (h y i e))
  have h₁ := eq false
  have h₂ := eq true
  simp only [negBit,decide_eq_true_eq,decide_eq_false_iff_not] at h₁ h₂
  split_ifs at h₁ h₂ <;> omega

lemma code_base_injective (p : Labels ι) (hp : (p none).val ∣ N)
    (hn : 0 < N) (K : ℕ) : Function.Injective (base len (code p) K N) := by
  have hN := (p none).property.factorization_pos_of_dvd hn.ne' hp
  have f (x : Vec ι) (m : ℕ) :
      (code p x * N^m).factorization (p none).val =
        m * N.factorization (p none).val := by
    rw [Nat.factorization_mul (code_pos _ _).ne' (pow_pos hn m).ne',
      Finsupp.add_apply,code_factors,Nat.factorization_pow]
    simp
  intro x y he
  unfold base at he
  have h : code p x * N^(D K * len y) = code p y * N^(D K * len x) := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp he
  have hm := congrArg (fun z : ℕ => z.factorization (p none).val) h
  rw [f,f] at hm
  have he' := Nat.eq_of_mul_eq_mul_right hN hm
  rw [he'] at h
  exact code_injective p (Nat.eq_of_mul_eq_mul_right (pow_pos hn _) h)

end Smyth.Spec
