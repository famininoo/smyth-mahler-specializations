import Smyth.Spectral.Ratios
/-!
With at most K short frequencies there is one common cluster of degrees
starting at the shortest, and K+1 consecutive times when that cluster
is separated by an integer gap on each side.
-/
namespace Smyth.Spec

variable {α : Type} {S : Finset α} {len : α → ℕ}
variable {K n h t s d : ℕ}

lemma free_slot (hS : S.card ≤ K) (R : α → ℕ → Prop)
    (hu : ∀ i ∈ S, ∀ x ≤ K, ∀ y ≤ K, R i x → R i y → x = y) :
    ∃ x ≤ K, ∀ i ∈ S, ¬R i x := by
  classical
  by_contra! bad
  have h : ∀ x : Fin (K+1), ∃ i : S, R i x.val := by
    intro x
    obtain ⟨i,hi,hh⟩ := bad x.val (by omega)
    exact ⟨⟨i,hi⟩,hh⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro x y he
    have hy := hf y
    rw [← he] at hy
    exact Fin.ext (hu _ (f x).property _ (by omega) _ (by omega) (hf x) hy)
  have ha := Fintype.card_le_of_injective f hinj
  simp at ha
  omega

def Front (K n h d : ℕ) := D K*d ≤ D K*n + h*n

lemma cluster (hS : S.card ≤ K) (len : α → ℕ) (n : ℕ) :
    ∃ h ≤ K, ∀ i ∈ S, Front K n h (len i) ∨ D K*n + (h+1)*n ≤ D K*len i := by
  obtain ⟨h,hh,he⟩ := free_slot hS (fun i j =>
      D K*n + j*n < D K*len i ∧ D K*len i < D K*n + (j+1)*n) (by
    rintro i _ x _ y _ ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    rcases lt_trichotomy x y with a|a|a
    · have h := Nat.mul_le_mul_right n (show x+1 ≤ y by omega)
      omega
    · exact a
    · have h := Nat.mul_le_mul_right n (show y+1 ≤ x by omega)
      omega)
  refine ⟨h,hh,fun i hi => ?_⟩
  specialize he i hi
  unfold Front
  omega

def GoodTime (S : Finset α) (len : α → ℕ) (K n t : ℕ) :=
  t < T K ∧ ∀ i ∈ S, ∀ s < T K, s ≠ t → ¬Near K n (len i) t s

lemma time_lt (hh : h ≤ K) (ht : t ≤ K) : (K+1)*h+t < T K := by
  have he := Nat.mul_le_mul_left (K+1) hh
  unfold T
  nlinarith

lemma consecutive (hS : S.card ≤ K) (len : α → ℕ) (hn : 0 < n) :
    ∃ r, ∀ t ≤ K, GoodTime S len K n (r+t) := by
  obtain ⟨r,hr,he⟩ := free_slot hS
    (fun i j => ∃ t ≤ K, ∃ s < T K, s ≠ (K+1)*j+t ∧ Near K n (len i) ((K+1)*j+t) s) (by
      rintro i _ x hx y hy ⟨t,ht,s,hs,hn',he⟩ ⟨u,hu,v,hv,_,he'⟩
      have h := near_unique hn (time_lt hx ht) hs (time_lt hy hu) hv hn' he he'
      have heq := congrArg (· / (K+1)) h
      simpa only [Nat.mul_add_div (by omega : 0 < K+1),
        Nat.div_eq_of_lt (by omega : t < K+1),Nat.div_eq_of_lt (by omega : u < K+1),
        Nat.add_zero] using heq)
  exact ⟨(K+1)*r, fun t ht => ⟨time_lt hr ht,
    fun i hi s hs hne h => he i hi ⟨t,ht,s,hs,hne,h⟩⟩⟩

def lo (K n t : ℕ) := q K t * n - n
def hi (K n t h : ℕ) := q K t * n + b K t * h * n

lemma lo_add (K n t : ℕ) : lo K n t + n = q K t * n :=
  Nat.sub_add_cancel (Nat.le_mul_of_pos_left n ((qpos K).trans_le (qge K t)))

lemma lo_le (K n t h : ℕ) : lo K n t ≤ hi K n t h := by
  unfold lo hi
  omega

lemma hi_bound (ht : t < T K) (hh : h ≤ K) (n : ℕ) :
    hi K n t h + n ≤ 2 * Q K * n := by
  have he := Nat.mul_le_mul_right n (q_bound ht hh)
  simpa only [hi,Nat.add_mul,one_mul] using he

lemma separation (ht : t < T K) (hh : h ≤ K) (hnear : ¬Near K n d t s) :
    q K s * d ≤ lo K n t ∨ hi K n t h + n ≤ q K s * d := by
  have h₁ : b K t * h + 1 ≤ H K := by
    have hm := Nat.mul_le_mul (show b K t ≤ B K + T K by unfold b; omega) hh
    have := bpos K
    unfold H
    nlinarith
  have h₂ : b K t * h * n + n ≤ H K * n := by
    simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right n h₁
  unfold Near at hnear
  unfold lo hi
  omega

lemma exact_slot (ht : t < T K) (hh : h ≤ K)
    (hd : n ≤ d) (hfront : Front K n h d ∨ D K*n + (h+1)*n ≤ D K*d)
    (hnear : s ≠ t → ¬Near K n d t s) :
    q K s*d ≤ lo K n t ∨
    (lo K n t + n ≤ q K s*d ∧ q K s*d ≤ hi K n t h ∧ s = t ∧ Front K n h d) ∨
    hi K n t h + n ≤ q K s*d := by
  by_cases he : s = t
  · subst s
    rcases hfront with he|he
    · refine Or.inr (Or.inl ⟨by rw [lo_add]; exact Nat.mul_le_mul_left _ hd,?_,rfl,he⟩)
      unfold Front at he
      unfold hi q
      nlinarith only [Nat.mul_le_mul_left (b K t) he]
    · right; right
      have hp : 0 < b K t := by unfold b;have := bpos K;omega
      have hne := Nat.le_mul_of_pos_left n hp
      unfold hi q
      nlinarith only [hne,Nat.mul_le_mul_left (b K t) he]
  · rcases separation ht hh (hnear he) with a|a
    · exact Or.inl a
    · exact Or.inr (Or.inr a)

end Smyth.Spec
