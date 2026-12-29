import Smyth.Arbitrary
import Smyth.Local.Scaled

/-! # An auxiliary polynomial separating the rays of integer rows. -/
noncomputable section
open MvPolynomial
namespace Smyth.Many

variable {ι : Type}

def auxiliaryTerm (c : ℕ) (p : Test ι → Nat.Primes) (t : Test ι) : MvPolynomial ι ℤ :=
  let q := (p t).val
  if t.2.2 then (C (↑(c*q):ℤ) - X t.1) * X t.2.1 - C (q:ℤ)
  else C (↑(c*q):ℤ) - (X t.1 + C (q:ℤ) * X t.2.1)

lemma auxiliaryTerm_norm (c : ℕ) (p : Test ι → Nat.Primes) {x : ι → ℂ}
    (hx : ∀ i, ‖x i‖ = 1) (t : Test ι) :
    ‖atTorus (auxiliaryTerm c p t) x‖ =
      ‖Smyth.coeff (c * (p t).val) (p t).val (x t.1) (if t.2.2 then (x t.2.1)⁻¹ else x t.2.1)‖ := by
  let q := (p t).val
  let i := t.1
  let j := t.2.1
  by_cases h : t.2.2 = true
  · have hn := nz (hx j)
    have e : atTorus (auxiliaryTerm c p t) x = x j * Smyth.coeff (c*q) q (x i) (x j)⁻¹ := by
      simp only [atTorus,auxiliaryTerm,if_pos h,eval₂_sub,
        eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom,Int.cast_natCast,Smyth.coeff]
      change ((↑(c*q):ℂ)-x i)*x j-q = _
      field_simp
      ring
    rw [e,norm_mul,hx j,one_mul,if_pos h]
  · simp only [atTorus,auxiliaryTerm,if_neg h,eval₂_sub,eval₂_add,eval₂_mul,
      eval₂_C,eval₂_X,Int.coe_castRingHom,Int.cast_natCast,Smyth.coeff]

variable [Fintype ι]

def auxiliary (C : ℕ) (p : Test ι → Nat.Primes) : MvPolynomial ι ℤ :=
  ∏ t, auxiliaryTerm C p t

lemma auxiliary_norm (C : ℕ) (p : Test ι → Nat.Primes) {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    ‖atTorus (auxiliary C p) x‖ = ∏ t : Test ι,
      ‖Smyth.coeff (C * (p t).val) (p t).val (x t.1) (if t.2.2 then (x t.2.1)⁻¹ else x t.2.1)‖ := by
  let e := eval₂Hom (Int.castRingHom ℂ) x
  change ‖e (∏ t, auxiliaryTerm C p t)‖ = _
  rw [map_prod,norm_prod]
  exact Finset.prod_congr rfl (fun t _ => auxiliaryTerm_norm C p hx t)

lemma auxiliary_ne {C : ℕ} (hC : 3 ≤ C) (p : Test ι → Nat.Primes)
    {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) : atTorus (auxiliary C p) x ≠ 0 := by
  rw [← norm_ne_zero_iff,auxiliary_norm C p hx]
  apply Finset.prod_ne_zero_iff.mpr
  intro t _
  exact norm_ne_zero_iff.mpr (coeff_ne (Local.gap hC (p t).property) (hx _).le
    (by split <;> simp [hx]))

lemma auxiliary_dvd (p : Test ι → Nat.Primes) (C : ℕ) (i : ι) :
    (MvPolynomial.C (((C * (p (i,i,false)).val : ℕ):ℤ)) -
      MvPolynomial.C (((p (i,i,false)).val+1:ℕ):ℤ) * MvPolynomial.X i) ∣ auxiliary C p := by
  classical
  let t : Test ι := (i,i,false)
  have e : MvPolynomial.C (((C * (p t).val : ℕ):ℤ)) -
      MvPolynomial.C (((p t).val+1:ℕ):ℤ) * MvPolynomial.X i = auxiliaryTerm C p t := by
    change _ = MvPolynomial.C (↑(C*(p t).val):ℤ) - (X i + MvPolynomial.C ((p t).val:ℤ) * X i)
    rw [Nat.cast_add,Nat.cast_one,map_add,map_one,add_mul,one_mul,add_comm _ (X i)]
  change MvPolynomial.C (((C * (p t).val : ℕ):ℤ)) -
      MvPolynomial.C (((p t).val+1:ℕ):ℤ) * MvPolynomial.X i ∣ _
  rw [e]
  exact Finset.dvd_prod_of_mem (auxiliaryTerm C p) (Finset.mem_univ t)

lemma auxiliary_full {C : ℕ} (hC : 3 ≤ C) (p : Test ι → Nat.Primes) : Full (auxiliary C p) := by
  apply full_of_width
  intro i
  obtain ⟨Q,hq⟩ := auxiliary_dvd p C i
  have hne : Q ≠ 0 := by
    intro he
    have h := auxiliary_ne hC p (x:=fun _ => 1) (fun _ => norm_one)
    rw [hq,he,mul_zero,atTorus,eval₂_zero] at h
    exact h rfl
  have ht := (p (i,i,false)).property.pos
  have hc : 0 < C := by omega
  rw [hq]
  exact width_factor Q hne i (by positivity) (by positivity)

def auxDir (c : ℕ) (p : Test ι → Nat.Primes) (u : ι → ℤ) (t : Test ι) :=
  dir (c * (p t).val) (p t).val (first u t) (second u t)

lemma row_aux_norm (c : ℕ) (p : Test ι → Nat.Primes) (u : ι → ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖along (auxiliary c p) u z‖ = ‖∏ t, auxDir c p u t z‖ := by
  have ht : ∀ i, ‖z ^ (u i)‖ = 1 := by intro i; rw [norm_zpow,hz,one_zpow]
  rw [norm_prod]
  exact (auxiliary_norm c p ht).trans (Finset.prod_congr rfl fun t _ => by
    unfold auxDir dir first second
    split <;> simp [*])

omit [Fintype ι] in
lemma good_aux {c : ℕ} (hc : 3 ≤ c) (p : Test ι → Nat.Primes) (u : ι → ℤ) (t : Test ι) :
    Good (auxDir c p u t) := good_dir (Local.gap hc (p t).property) _ _

end Smyth.Many
