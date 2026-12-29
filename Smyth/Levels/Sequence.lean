import Smyth.Levels.Project

/-! First read all binary column relations. Each later scalar comparison
determines the next support size, with no restriction on rank. -/
noncomputable section
open Smyth.Many Smyth.Spec.Family Finset
open scoped Classical
namespace Smyth.Spec.Levels

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
  {A : Columns κ ι} {B : Columns ρ ι} {d n : ℕ}

lemma same_component {p : Labels ι} {K N W : ℕ} (h : Controls p K W)
    (hN : 2*W ≤ N) (hc : scaledCost ι K W < N) (he : Same A B) :
    matrixMeasure (poly p K N) A = matrixMeasure (poly p K N) B := by
  have hw := h.1
  have hp : 0 < N := by omega
  let L := N^(2*Q K)
  have hL : N ≤ L := Nat.le_self_pow (Nat.mul_pos (by decide) (qpos K)).ne' _
  have hm : mainCost ι K W < L := by
    refine lt_of_le_of_lt ?_ (hc.trans_le hL)
    unfold mainCost scaledCost
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  let y := (mainCost ι K W:ℝ) / (L:ℝ)
  have hy : y < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hm)
  by_contra hne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne)) hy
  have hnt : y^(n+1) < |matrixMeasure (poly p K N) A - matrixMeasure (poly p K N) B| :=
    (pow_le_pow_of_le_one (by unfold y;positivity) hy.le (Nat.le_succ n)).trans_lt hn
  have hz : Changes A B (n+1) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun x hx => (mem_changes.mp hx).2 (he x))
  have hb := main_bound h hN (Nat.succ_pos n) A B
  rw [hz,total] at hb
  simp only [sum_empty,sum_const_zero,add_zero] at hb
  unfold y at hnt
  rw [div_pow,div_lt_iff₀ (by positivity)] at hnt
  unfold L at hnt
  rw [Nat.cast_pow,←pow_mul] at hnt
  exact hnt.not_ge hb

lemma equal_measure (s : Phase ι d) (h : Agree A B d) :
    matrixMeasure (product s) A = matrixMeasure (product s) B := by
  rw [measure,measure,result,result]
  apply sum_congr rfl
  intro j _
  simp only [pow_one]
  let K := Chart.caps (Axes (ι:=ι) (d:=d))
  have hc : scaledCost (Axes j) K s.W <
      s.N := by
    have hb : scaledCost (Axes j) K s.W ≤ budget (Axes (ι:=ι) (d:=d)) K s.W := by
      refine le_trans (single_le_sum (f:=fun u : Sections ι d => scaledCost (Axes u) K s.W)
        (fun _ _ => Nat.zero_le _) (mem_univ j)) ?_
      unfold budget
      omega
    have ha := abscost.trans_lt s.large
    exact lt_of_le_of_lt (hb.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) ha
  exact same_component (s.h j) s.dom hc (agree_iff.mp h j.val j.property)

omit [Fintype κ] [Fintype ρ] in
lemma agree_two_iff : Agree A B 2 ↔ Equations A B := by
  refine ⟨fun h i j a b => ?_,eq_two⟩
  let x : Vec ι := a • Pi.single i (1:ℤ) - b • Pi.single j (1:ℤ)
  have hs : ({i,j} : Finset ι).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hw : Within {i,j} x := by
    intro u hu
    simp only [mem_insert,mem_singleton,not_or] at hu
    simp [x,Pi.single_eq_of_ne hu.1,Pi.single_eq_of_ne hu.2]
  have he := h _ hs x hw
  simpa [Hit,funext_iff,imageVec_apply,x,Pi.single_apply,ite_mul,mul_ite,sub_mul,
    sum_sub_distrib,sub_eq_zero,Smyth.Many.Rel] using he

def stage (ι : Type) [Fintype ι] : ℕ → MvPolynomial ι ℤ
  | 0 => productPoly (primeList ι)
  | j+1 => product (Classical.choice (Chart.schedule (Axes (ι:=ι) (d:=j+3))))

theorem stage_properties (ι : Type) [Fintype ι] (j : ℕ) :
    Full (stage ι j) ∧ ∀ x : ι → ℂ, (∀ i, ‖x i‖ = 1) → atTorus (stage ι j) x ≠ 0 := by
  cases j with
  | zero => exact ⟨full_of_width (product_width _),torus_ne _⟩
  | succ j => exact ⟨full _ (by omega),no_zeros _⟩

omit [Fintype κ] [Fintype ρ] in
lemma agree_mono (h : Agree A B d) (hd : n ≤ d) : Agree A B n :=
  fun S hs => h S (hs.trans hd)

theorem stage_zero :
    matrixMeasure (stage ι 0) A = matrixMeasure (stage ι 0) B ↔ Agree A B 2 := by
  rw [agree_two_iff,stage,equations_iff]

theorem next_stage (h : Agree A B (n+2)) :
    matrixMeasure (stage ι (n+1)) A = matrixMeasure (stage ι (n+1)) B ↔ Agree A B (n+3) := by
  rw [stage]
  exact ⟨advance _ h,equal_measure _⟩

theorem through (m : ℕ) (hm : 1 ≤ m) :
    (∀ i < m, matrixMeasure (stage ι i) A = matrixMeasure (stage ι i) B) ↔
      Agree A B (m+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      simpa using (stage_zero (A:=A) (B:=B))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    constructor
    · intro he
      have h := (ih (Nat.succ_pos _)).mp (fun i hi => he _ (Nat.lt_succ_of_lt hi))
      exact (next_stage h).mp (he _ (Nat.lt_succ_self _))
    · intro ha i hi
      have h := agree_mono ha (show n+2 ≤ n+3 by omega)
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact (next_stage h).mpr ha
      · exact (ih (Nat.succ_pos _)).mpr h _ hl

end Smyth.Spec.Levels
