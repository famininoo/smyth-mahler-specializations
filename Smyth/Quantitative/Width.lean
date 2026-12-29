import Smyth.Spectral.Product

/-! The principal product is full-dimensional by itself.
On a monomial line minimizing the degree in all other coordinates, only
the constant and one linear term of the all-positive factor can contribute. -/
noncomputable section
open Smyth.Many Finset MvPolynomial
open scoped Classical
namespace Smyth.Spec
variable {ι : Type} [Fintype ι]

lemma linear_width {P : MvPolynomial ι ℤ} (hp : P ≠ 0) (i : ι) {a : ℤ} (ha : a ≠ 0) :
    Width ((C a - ∑ j : ι, X j) * P) i := by
  let w (u : ι →₀ ℕ) := ∑ j ∈ univ.erase i, u j
  obtain ⟨m,hm,hmin⟩ := P.support.exists_min_image w (support_nonempty.mpr hp)
  let S := P.support.filter (fun z => ∀ l, l ≠ i → z l = m l)
  have hs : S.Nonempty := ⟨m,mem_filter.mpr ⟨hm,fun _ _ => rfl⟩⟩
  obtain ⟨u,hu,hlo⟩ := S.exists_min_image (fun z => z i) hs
  obtain ⟨v,hv,hhi⟩ := S.exists_max_image (fun z => z i) hs
  obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
  have he (z : ι →₀ ℕ) (hz : ∀ l, l ≠ i → z l = m l) :
      MvPolynomial.coeff z ((C a - ∑ j : ι, X j)*P) =
        a * MvPolynomial.coeff z P - MvPolynomial.coeff z (X i*P) := by
    rw [sub_mul,coeff_sub,coeff_C_mul,sum_mul,coeff_sum,sum_eq_single i]
    · intro j _ hj
      rw [coeff_X_mul']
      split
      next hn =>
        have hpos := Finsupp.mem_support_iff.mp hn
        by_contra hh
        have hsmall : w (z - Finsupp.single j 1) < w m := by
          apply sum_lt_sum
          · intro l hl
            rw [Finsupp.tsub_apply,hz l (mem_erase.mp hl).1]
            exact Nat.sub_le _ _
          · refine ⟨j,mem_erase.mpr ⟨hj,mem_univ j⟩,?_⟩
            rw [Finsupp.tsub_apply,Finsupp.single_eq_same,←hz j hj]
            omega
        exact hsmall.not_ge (hmin _ (mem_support_iff.mpr hh))
      next => rfl
    · simp
  have hx : MvPolynomial.coeff u (X i*P) = 0 := by
    rw [coeff_X_mul']
    split
    next h =>
      have hp := Finsupp.mem_support_iff.mp h
      by_contra hb
      have hl : u - Finsupp.single i 1 ∈ S :=
        mem_filter.mpr ⟨mem_support_iff.mpr hb,fun j hj => by simp [Ne.symm hj,hu₂ j hj]⟩
      have h := hlo _ hl
      simp only [Finsupp.tsub_apply,Finsupp.single_eq_same] at h
      omega
    next => rfl
  have hy : ∀ j, j ≠ i → (Finsupp.single i 1 + v : ι →₀ ℕ) j = m j := by
    intro j hj; simp [Ne.symm hj,hv₂ j hj]
  have hz : MvPolynomial.coeff (Finsupp.single i 1 + v) P = 0 := by
    by_contra hc
    have h := hhi _ (mem_filter.mpr ⟨mem_support_iff.mpr hc,hy⟩)
    simp at h
  refine ⟨u,?_,Finsupp.single i 1 + v,?_,?_,?_⟩
  · rw [mem_support_iff,he u hu₂,hx,sub_zero]
    exact mul_ne_zero ha (mem_support_iff.mp hu₁)
  · rw [mem_support_iff,he _ hy,hz,coeff_X_mul,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mem_support_iff.mp hv₁)
  · have h := hlo _ hv
    simp only [Finsupp.add_apply,Finsupp.single_eq_same]
    omega
  · exact fun j hj => (hu₂ _ hj).trans (hy _ hj).symm

lemma principal_full {p : Labels ι} {K N W : ℕ} (h : Controls p K W) (hN : 2*W ≤ N) :
    Full (poly p K N) := by
  have hd : factor p K N 0 (fun _ => false) ∣ poly p K N := by
    unfold poly
    apply dvd_trans _ (dvd_prod_of_mem _ (mem_range.mpr (tpos K)))
    exact dvd_prod_of_mem _ (mem_univ (fun _ => false))
  obtain ⟨Z,hz⟩ := hd
  have hne : Z ≠ 0 := by
    intro he
    have hh := poly_ne h hN (x:=fun _ => 1) (fun _ => norm_one)
    rw [hz,he,mul_zero,atTorus,eval₂_zero] at hh
    exact hh rfl
  have h₁ : factor p K N 0 (fun _ => false) =
      C (↑(N^q K 0):ℤ) - ∑ j : ι, X j := by
    simp [factor,flip,move,amount]
  rw [hz,h₁]
  have hn : 0 < N := by have := h.1;omega
  exact full_of_width (fun i => linear_width hne i (by positivity))

end Smyth.Spec
