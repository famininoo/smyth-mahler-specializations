import Smyth.Weighted.Polynomial
import Smyth.Weighted.Bound

/-!
A uniform separation bound with one polynomial, for all ranks and all
pairs whose common lattice meets the stated condition on its sections.
-/
noncomputable section
open Smyth.Many Finset
open scoped Classical
namespace Smyth.Spec.Family

variable {ι : Type} [Fintype ι]

lemma common_control (p : Keys ι) (K : ℕ) :
    ∃ W, 2 ≤ W ∧ ∀ j, Controls (part p j) K W := by
  choose w hw using (fun j => controls (part p j) K)
  refine ⟨2 + ∑ j,w j,Nat.le_add_right _ _,fun j => ⟨Nat.le_add_right _ _,?_⟩⟩
  intro t ht σ
  exact ((hw j).2 t ht σ).trans
    ((single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (Nat.le_add_left _ _))

def Distinguishes (P : MvPolynomial (Fin k) ℤ) (R : ℕ) (α : ℝ) :=
  ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k))
    (d : ℕ), First A B d → Allowed A B R d →
    α ^ d < |matrixMeasure P A - matrixMeasure P B|

theorem weighted (k R : ℕ) (hR : 0 < R) :
    ∃ (P : MvPolynomial (Fin k) ℤ) (α : ℝ), Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      0 < α ∧ α < 1 ∧ Distinguishes P R α := by
  let L := 4*R+1
  have hL : 4*R < L := Nat.lt_succ_self _
  have hp : 0 < L := Nat.succ_pos _
  let K := quota (Fin k) L R
  let p : Keys (Fin k) := labels _
  obtain ⟨W,hw,h⟩ := common_control p K
  let c := ceiling K (budget (Coord (ι:=Fin k)) K W)
  let N := (p none).val * (c + 2*W + 1)
  have hle : c + 2*W + 1 ≤ N := Nat.le_mul_of_pos_left _ (p none).property.pos
  have hN : 2*W ≤ N := by omega
  have hg : c < N := by omega
  have hn : 1 < N := by omega
  have h₁ : (1:ℝ) < (N:ℝ)^(2 * Q K * L^k) :=
    one_lt_pow₀ (by exact_mod_cast hn) (by have := qpos K;positivity)
  refine ⟨blend p K N L,1/(N:ℝ)^(2 * Q K * L^k),blend_full h hN hp,
    fun x hx => blend_ne h hN hp hx,by positivity,
    (div_lt_one (by positivity)).mpr h₁,?_⟩
  intro r s A B d hd hcond
  obtain ⟨n,hn',he,hi,j,v,hv,hℓ⟩ := weighted_first hp hd
  have hcard := event_bound hR hL hn' he hi hcond
  have hdiv : (p none).val ∣ N := dvd_mul_right _ _
  have hgap := gap h hN hg hdiv (fun j => weight_pos hp j) hn' hi hcard hv hℓ
  rw [blended h hN hp,blended h hN hp,div_pow,one_pow,←pow_mul,div_lt_iff₀ (by positivity)]
  apply hgap.trans_le
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply pow_le_pow_right₀ (by exact_mod_cast hn.le)
  rw [Fintype.card_fin] at he
  rw [mul_assoc (2*Q K) (L^k) d]
  exact Nat.mul_le_mul_left _ he

theorem coordinate_sections (k R : ℕ) (hR : 0 < R) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        SHNF A → SHNF B → (∀ d, First A B d → Allowed A B R d) →
          matrixMeasure P A = matrixMeasure P B → r = s ∧ HEq A B := by
  obtain ⟨P,α,hP,ht,ha,_,hh⟩ := weighted k R hR
  refine ⟨P,hP,ht,fun r s A B hA hB h he => hA.unique hB ?_⟩
  change Same A B
  by_contra hne
  obtain ⟨d,_,hi,x,hx,hl⟩ := smallest_change hne
  have hd : First A B d := ⟨⟨x,(mem_changes.mp hx).2,hl⟩,hi⟩
  have hlt := hh r s A B d hd (h d hd)
  rw [he,sub_self,abs_zero] at hlt
  exact hlt.not_ge (pow_nonneg ha.le _)

end Smyth.Spec.Family
