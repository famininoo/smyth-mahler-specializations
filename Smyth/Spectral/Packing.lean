import Smyth.MatrixIntegral
import Mathlib.Data.ZMod.Basic

/-!
The support of the first Fourier terms can be bounded by a residue count
when the two relation lattices have trivial intersection.
-/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec

variable {ι κ ρ : Type} [Fintype ι]

abbrev Vec (ι : Type) := ι → ℤ

def len (x : Vec ι) : ℕ := ∑ i, (x i).natAbs
def imageVec (A : Columns κ ι) (x : Vec ι) : κ → ℤ := ∑ i, x i • A i
def Hit (A : Columns κ ι) (x : Vec ι) : Prop := imageVec A x = 0

variable {A : Columns κ ι} {B : Columns ρ ι} {n : ℕ} {x y : Vec ι}

lemma imageVec_apply (A : Columns κ ι) (x : Vec ι) (j : κ) :
    imageVec A x j = ∑ i, x i * A i j := by
  simp [imageVec,Finset.sum_apply]

@[simp] lemma hit_zero (A : Columns κ ι) : Hit A 0 := by simp [Hit,imageVec]
@[simp] lemma len_zero (ι : Type) [Fintype ι] : len (0 : Vec ι) = 0 := by simp [len]

lemma hit_sub (hx : Hit A x) (hy : Hit A y) : Hit A (x-y) := by
  unfold Hit imageVec at *
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,hx,hy,sub_zero]

lemma hit_smul {a : ℤ} (ha : a ≠ 0) : Hit A (a • x) ↔ Hit A x := by
  have eq : imageVec A (a • x) = a • imageVec A x := by
    simp [imageVec,smul_sum,mul_assoc]
  unfold Hit
  rw [eq]
  constructor
  · intro h
    funext j
    exact (mul_eq_zero.mp (congrFun h j : a * imageVec A x j = 0)).resolve_left ha
  · intro h; rw [h,smul_zero]

lemma len_coord (x : Vec ι) (i : ι) : (x i).natAbs ≤ len x :=
  single_le_sum (f:=fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma len_eq_zero : len x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have := len_coord x i
    change x i = 0
    omega
  · rintro rfl
    exact len_zero _

lemma len_sub (x y : Vec ι) : len (x-y) ≤ len x + len y := by
  unfold len
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => Int.natAbs_sub_le _ _)

lemma len_smul (x : Vec ι) (a : ℤ) : len (a • x) = a.natAbs * len x := by
  simp [len,Int.natAbs_mul,mul_sum]

def Different (A : Columns κ ι) (B : Columns ρ ι) (x : Vec ι) : Prop :=
  ¬(Hit A x ↔ Hit B x)

def Changes (A : Columns κ ι) (B : Columns ρ ι) (n : ℕ) : Finset (Vec ι) :=
  (Fintype.piFinset (fun _ : ι => Finset.Icc (-(2*n : ℤ)) (2*n))).filter
    (fun x => len x ≤ 2*n ∧ Different A B x)

lemma mem_changes : x ∈ Changes A B n ↔ len x ≤ 2*n ∧ Different A B x := by
  rw [Changes,mem_filter]
  refine and_iff_right_of_imp (fun he => ?_)
  apply Fintype.mem_piFinset.mpr
  intro i
  have := (len_coord x i).trans he.1
  rw [mem_Icc]
  omega

def Initial (A : Columns κ ι) (B : Columns ρ ι) (n : ℕ) :=
  ∀ x, Different A B x → n ≤ len x

def Apart (A : Columns κ ι) (B : Columns ρ ι) :=
  ∀ x, Hit A x → Hit B x → x = 0

lemma shorter (ha : Apart A B) (h : Initial A B n) (hx : Hit A x) (hl : len x < n) : x = 0 := by
  apply ha _ hx
  by_contra hb
  exact (h x (fun e => hb (e.mp hx))).not_gt hl

lemma packing {s : Finset (Vec ι)} (hc : ∀ v ∈ s, Hit A v ∧ len v ≤ 2*n)
    (hn : 0 < n) (hshort : ∀ v, Hit A v → len v < n → v = 0) :
    s.card ≤ 5^Fintype.card ι := by
  let f (v : Vec ι) (i : ι) := (v i : ZMod 5)
  have hi : Set.InjOn f ↑s := by
    intro v hv u hu h
    obtain ⟨hv₁,hv₂⟩ := hc v hv
    obtain ⟨hu₁,hu₂⟩ := hc u hu
    have hdiv (i : ι) : ∃ w : ℤ, u i - v i = 5 * w :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 5).mp (congrFun h i)
    choose w hw using hdiv
    have he : u-v = (5:ℤ) • w := funext hw
    have hh := hit_sub hu₁ hv₁
    rw [he,hit_smul (by decide : (5:ℤ) ≠ 0)] at hh
    have hlen := len_sub u v
    rw [he,len_smul] at hlen
    norm_num at hlen
    have hz := hshort w hh (by omega)
    rw [hz,smul_zero] at he
    exact (sub_eq_zero.mp he).symm
  have hb := card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hi
  simpa only [card_univ,Fintype.card_fun,ZMod.card] using hb

def capacity (ι : Type) [Fintype ι] : ℕ := 2 * 5^Fintype.card ι

lemma changes_card (ha : Apart A B) (hn : 0 < n) (h : Initial A B n) :
    (Changes A B n).card ≤ capacity ι := by
  let s := Changes A B n
  let s₁ := s.filter (Hit A)
  let s₂ := s.filter (Hit B)
  have he : s ⊆ s₁ ∪ s₂ := by
    intro v hv
    have he := (mem_changes.mp hv).2
    rw [mem_union]
    unfold s₁ s₂
    rw [mem_filter,mem_filter]
    unfold Different at he
    tauto
  have h₁ : s₁.card ≤ 5^Fintype.card ι :=
    packing (A:=A) (fun v hv => ⟨(mem_filter.mp hv).2,
      (mem_changes.mp (mem_filter.mp hv).1).1⟩) hn (fun _ => shorter ha h)
  have h₂ : s₂.card ≤ 5^Fintype.card ι :=
    packing (A:=B) (fun v hv => ⟨(mem_filter.mp hv).2,
      (mem_changes.mp (mem_filter.mp hv).1).1⟩) hn
      (fun _ => shorter (B:=A) (fun v h₁ h₂ => ha v h₂ h₁) (fun v hv => h v (fun e => hv e.symm)))
  unfold capacity
  rw [two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans (add_le_add h₁ h₂))

lemma first_change (he : ∃ x, Different A B x) :
    ∃ n, 0 < n ∧ Initial A B n ∧ ∃ x ∈ Changes A B n, len x = n := by
  have h : ∃ n, ∃ x, Different A B x ∧ len x = n := by
    obtain ⟨x,hx⟩ := he
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hl⟩ := Nat.find_spec h
  have hp : 0 < len x := by
    by_contra! hh
    have hz := len_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    simp [Different,hz] at hx
  exact ⟨_,hl ▸ hp,fun v hv => Nat.find_min' h ⟨v,hv,rfl⟩,x,
    mem_changes.mpr ⟨by omega,hx⟩,hl⟩

end Smyth.Spec
