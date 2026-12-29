import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
A short interval of consecutive positive integers has distinct off-diagonal
ratios if the left endpoint is large enough. The scale D turns the separation
of these ratios into an integer gap for extracting sums of Fourier terms.
-/
namespace Smyth.Spec

def T (K : ℕ) := (K+1)^2
def B (K : ℕ) := T K ^ 2 + T K + 1
def b (K t : ℕ) := B K + t
def H (K : ℕ) := (K+2)*(B K + T K)
def D (K : ℕ) := 4*(B K + T K)*H K
def q (K t : ℕ) := D K * b K t
def Q (K : ℕ) := D K * B K

lemma tpos (K : ℕ) : 0 < T K := by unfold T; positivity
lemma bpos (K : ℕ) : 0 < B K := by unfold B; positivity
lemma blt (K : ℕ) : T K < B K := by unfold B; omega
lemma dpos (K : ℕ) : 0 < D K := by have := bpos K; unfold D H; positivity
lemma qpos (K : ℕ) : 0 < Q K := Nat.mul_pos (dpos K) (bpos K)
lemma qge (K t : ℕ) : Q K ≤ q K t :=
  Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

variable {K t s u v n d : ℕ}

lemma small_prod (ht : t < T K) (hs : s < T K) : t*s < B K := by
  have h := Nat.mul_le_mul ht.le hs.le
  unfold B
  rw [sq]
  omega

lemma ratio (ht : t < T K) (hs : s < T K) (hu : u < T K) (hv : v < T K)
    (hne : s ≠ t) (eq : b K t * b K v = b K u * b K s) : t = u ∧ s = v := by
  have h := small_prod ht hv
  have h' := small_prod hu hs
  have eq' : B K * (t+v) + t*v = B K * (u+s) + u*s := by
    unfold b at eq
    nlinarith only [eq]
  have hh := congrArg (· / B K) eq'
  simp only [Nat.mul_add_div (bpos K),Nat.div_eq_of_lt h,Nat.div_eq_of_lt h',Nat.add_zero] at hh
  have pp : t*v = u*s := by rw [hh] at eq'; omega
  rcases lt_or_gt_of_ne hne with hst | hst
  · rcases lt_trichotomy t u with htu|rfl|hut
    · nlinarith [congrArg (· * t) hh, pp]
    · exact ⟨rfl, by omega⟩
    · nlinarith [congrArg (· * t) hh, pp]
  · rcases lt_trichotomy t u with htu|rfl|hut
    · nlinarith [congrArg (· * t) hh, pp]
    · exact ⟨rfl, by omega⟩
    · nlinarith [congrArg (· * t) hh, pp]

def Near (K n d t s : ℕ) :=
  q K s * d ≤ q K t * n + H K * n ∧ q K t * n ≤ q K s * d + H K * n

lemma near_le (hn : 0 < n) (hs : s < T K) (hv : v < T K)
    (h : Near K n d t s) (h' : Near K n d u v) :
    b K t * b K v ≤ b K u * b K s := by
  have a := Nat.mul_le_mul_right (b K v) h.2
  have a' := Nat.mul_le_mul_right (b K s) h'.1
  unfold q at a a'
  have bound : (b K s + b K v) * H K < D K := by
    apply Nat.mul_lt_mul_of_pos_right
    · unfold b
      omega
    · unfold H
      have := bpos K
      positivity
  have hh := Nat.mul_lt_mul_of_pos_right bound hn
  by_contra! hbad
  have hc := Nat.mul_le_mul_left (D K * n) (Nat.succ_le_of_lt hbad)
  nlinarith only [hc,hh,a,a']

lemma near_unique (hn : 0 < n) (ht : t < T K) (hs : s < T K) (hu : u < T K)
    (hv : v < T K) (hne : s ≠ t)
    (h : Near K n d t s) (h' : Near K n d u v) : t = u :=
  (ratio ht hs hu hv hne (le_antisymm (near_le hn hs hv h h')
    (near_le hn hv hs h' h))).1

lemma q_bound (ht : t < T K) (h : u ≤ K) :
    q K t + b K t * u + 1 ≤ 2 * Q K := by
  have h₁ : b K t * u + 1 ≤ D K := by
    have hb : b K t * u ≤ K * (B K + T K) := by
      rw [mul_comm]
      exact Nat.mul_le_mul h (by unfold b;omega)
    have hh : b K t * u + 1 ≤ H K := by
      have := bpos K
      unfold H
      nlinarith
    have he : H K ≤ 4 * (B K + T K) * H K :=
      Nat.le_mul_of_pos_left _ (by have := bpos K;omega)
    exact hh.trans he
  have ht' := Nat.mul_le_mul_left (D K) (show t+1 ≤ B K by have := blt K; omega)
  unfold b at h₁
  unfold q b Q
  nlinarith only [h₁,ht']

end Smyth.Spec
