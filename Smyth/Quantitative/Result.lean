import Smyth.Quantitative.Separation
import Smyth.Quantitative.Width

/-!
Quantitative separation of pairs of integer matrices in every rank.
For any prescribed ratio R the polynomial is independent of the entries,
row counts, and the height of the first noncommon relation.
-/
noncomputable section
open Smyth.Many
namespace Smyth.Spec

def Separates (P : MvPolynomial (Fin k) ℤ) (R : ℕ) (α β : ℝ) :=
  ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k))
    (n : ℕ), First A B n → Shared A B R n →
    α^n < |matrixMeasure P A - matrixMeasure P B| ∧
    |matrixMeasure P A - matrixMeasure P B| ≤ β^n

theorem quantitative (k R : ℕ) (hR : 0 < R) :
    ∃ (P : MvPolynomial (Fin k) ℤ) (α β : ℝ), Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      0 < α ∧ α < β ∧ β < 1 ∧ Separates P R α β := by
  let K := seats (Fin k) R
  let p := labels (Fin k)
  obtain ⟨W,h⟩ := controls p K
  let E := envelope (Fin k) K W
  let M := ceiling K E + 2*W + 1
  let N := (p none).val * M
  have hle : M ≤ N := Nat.le_mul_of_pos_left _ (p none).property.pos
  have hp : 0 < E := by unfold E envelope;omega
  have hN : 2*W ≤ N := by unfold M at hle;omega
  have hg : ceiling K E < N := by unfold M at hle;omega
  have hn : 1 < N := by have := h.1;omega
  have h₁ : E < N ^ Q K :=
    (lt_of_le_of_lt (by omega : E ≤ 2*E) (abscost.trans_lt hg)).trans_le
      (Nat.le_self_pow (qpos K).ne' _)
  have h₂ : (1:ℝ) < (N:ℝ)^Q K :=
    one_lt_pow₀ (by exact_mod_cast hn) (qpos K).ne'
  refine ⟨poly p K N,1/(N:ℝ)^(2*Q K),(E:ℝ)/(N:ℝ)^Q K,principal_full h hN,
    fun x hx => poly_ne h hN hx,by positivity,?_,?_,?_⟩
  · rw [two_mul,pow_add,div_lt_div_iff₀ (by positivity) (by positivity)]
    have h₃ : (1:ℝ) ≤ E := by exact_mod_cast hp
    rw [one_mul,←mul_assoc]
    exact lt_mul_of_one_lt_left (by positivity) (one_lt_mul_of_le_of_lt h₃ h₂)
  · exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h₁)
  · intro r s A B n hfirst hshared
    have hn₀ : 0 < n := by
      obtain ⟨x,hx,he⟩ := hfirst.1
      by_contra! hn'
      have hz := len_eq_zero.mp (show len x = 0 by omega)
      simp [Different,hz] at hx
    have hcard := shared_card hR hshared hn₀ hfirst.2
    have hd : (p none).val ∣ N := dvd_mul_right _ _
    have hh := separation_bounds h hN hfirst hd hg hcard
    rw [div_pow,div_pow,one_pow,←pow_mul,←pow_mul,
      div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    exact hh

theorem bounded_ratio (k R : ℕ) (hR : 0 < R) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        SHNF A → SHNF B → (∀ n, First A B n → Shared A B R n) →
        matrixMeasure P A = matrixMeasure P B → r = s ∧ HEq A B := by
  obtain ⟨P,α,β,hP,ht,ha,_,_,hs⟩ := quantitative k R hR
  refine ⟨P,hP,ht,fun r s A B hA hB hh he => hA.unique hB ?_⟩
  change Same A B
  by_contra hne
  obtain ⟨n,_,hi,x,hx,hl⟩ := smallest_change hne
  have hn : First A B n := ⟨⟨x,(mem_changes.mp hx).2,hl⟩,hi⟩
  have hlt := (hs r s A B n hn (hh n hn)).1
  rw [he,sub_self,abs_zero] at hlt
  exact hlt.not_ge (pow_nonneg ha.le _)

end Smyth.Spec
