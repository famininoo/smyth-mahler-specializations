import Smyth.Encode
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Pi

/-!
# Full exponent dimension for the prime-indexed construction

If a nonzero multivariate polynomial has a factor A − B Xᵢ with nonzero
constant coefficients, examine a line in its support parallel to the i-th
axis. The two extreme terms of that line in the quotient survive in
different degrees of the product.
-/
noncomputable section
namespace Smyth.Many
open MvPolynomial
variable {ι : Type}

def Width (P : MvPolynomial ι ℤ) (i : ι) : Prop :=
  ∃ u ∈ P.support, ∃ v ∈ P.support, u i < v i ∧ ∀ j, j ≠ i → u j = v j

lemma width_factor (Q : MvPolynomial ι ℤ) (hq : Q ≠ 0) (i : ι)
    {A B : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) :
    Width ((C A - C B * X i)*Q) i := by
  classical
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hq
  let S := Q.support.filter (fun r => ∀ j, j ≠ i → r j = m j)
  have hs : S.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,fun _ _ => rfl⟩⟩
  obtain ⟨u,hu,hmin⟩ := S.exists_min_image (fun r => r i) hs
  obtain ⟨v,hv,hmax⟩ := S.exists_max_image (fun r => r i) hs
  obtain ⟨hu',hu''⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv',hv''⟩ := Finset.mem_filter.mp hv
  have hh : u i ≤ v i := hmin v hv
  have hlo : MvPolynomial.coeff u (X i * Q) = 0 := by
    rw [coeff_X_mul']
    split
    · rename_i hi
      have hi' : u i ≠ 0 := Finsupp.mem_support_iff.mp hi
      by_contra he
      have hm' : u - Finsupp.single i 1 ∈ S :=
        Finset.mem_filter.mpr ⟨mem_support_iff.mpr he,fun j hj => by
          simp [Ne.symm hj,hu'' j hj]⟩
      have hl : u i ≤ (u - Finsupp.single i 1 : ι →₀ ℕ) i := hmin _ hm'
      simp only [Finsupp.tsub_apply,Finsupp.single_eq_same] at hl
      omega
    · rfl
  have hhi : MvPolynomial.coeff (Finsupp.single i 1 + v) Q = 0 := by
    by_contra he
    have hm' : Finsupp.single i 1 + v ∈ S :=
      Finset.mem_filter.mpr ⟨mem_support_iff.mpr he,fun j hj => by
        simp [Ne.symm hj,hv'' j hj]⟩
    have hl : (Finsupp.single i 1 + v : ι →₀ ℕ) i ≤ v i := hmax _ hm'
    simp at hl
  refine ⟨u,?_,Finsupp.single i 1 + v,?_,?_,?_⟩
  · rw [mem_support_iff, sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,hlo,
      mul_zero,sub_zero]
    exact mul_ne_zero ha (mem_support_iff.mp hu')
  · rw [mem_support_iff, sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,hhi,
      coeff_X_mul, mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hb (mem_support_iff.mp hv'))
  · simp only [Finsupp.add_apply,Finsupp.single_eq_same]
    omega
  · intro j hj
    simp [Ne.symm hj,hu'' j hj,hv'' j hj]

lemma product_width [Fintype ι] (p : Test ι → Nat.Primes) (i : ι) :
    Width (productPoly p) i := by
  classical
  let t : Test ι := (i,i,false)
  let Q := ∏ s ∈ Finset.univ.erase t, testAt p s
  have h : productPoly p = testAt p t * Q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
  have hq : Q ≠ 0 := fun e => product_ne p (h.trans (by rw [e,mul_zero]))
  let q := (p t).val
  have hq' : 0 < q := (p t).property.pos
  have e : testAt p t = C (↑(2*q):ℤ) - C (1+(q:ℤ)) * X i := by
    change C (↑(2*q):ℤ) - (X i + C (q:ℤ) * X i) = _
    rw [map_add,map_one,add_mul,one_mul]
  rw [h,e]
  exact width_factor Q hq i (by omega) (by omega)

end Smyth.Many
