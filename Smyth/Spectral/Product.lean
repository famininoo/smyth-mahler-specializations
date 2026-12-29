import Smyth.Spectral.Sizes
import Smyth.Spectral.Taylor

/-!
Clear negative powers of the individual variables by a monomial. This
gives ordinary integer polynomials while retaining every Fourier direction.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset Smyth.Many MvPolynomial
open scoped Classical
namespace Smyth.Spec

variable {ι κ : Type} [Fintype ι]
variable {p : Labels ι} {K N W t : ℕ}
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

def flip (σ : ι → Bool) (i : ι) : MvPolynomial ι ℤ := if σ i then X i else 1

def move (σ : ι → Bool) (i : ι) : MvPolynomial ι ℤ :=
  (∏ j ∈ univ.erase i, flip σ j) * (if σ i then 1 else X i)

def factor (p : Labels ι) (K N t : ℕ) (σ : ι → Bool) : MvPolynomial ι ℤ :=
  C (↑(N ^ q K t):ℤ) * (∏ j, flip σ j) - ∑ i, C (↑(amount p t σ i):ℤ) * move σ i

def poly (p : Labels ι) (K N : ℕ) : MvPolynomial ι ℤ :=
  ∏ t ∈ range (T K), ∏ σ, factor p K N t σ

def mix (p : Labels ι) (t : ℕ) (σ : ι → Bool) (x : ι → ℂ) :=
  ∑ i, (amount p t σ i : ℂ) * twist (σ i) (x i)

lemma factor_norm (p : Labels ι) (K N t : ℕ) (σ : ι → Bool)
    {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    ‖atTorus (factor p K N t σ) x‖ = ‖(↑(N ^ q K t):ℂ) - mix p t σ x‖ := by
  let e := eval₂Hom (Int.castRingHom ℂ) x
  let z := ∏ j, e (flip σ j)
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_prod]
    apply prod_eq_one
    intro i _
    cases h : σ i <;> simp [flip,h,e,hx]
  have hm (i : ι) : e (move σ i) = z * twist (σ i) (x i) := by
    have h : z = e (flip σ i) * ∏ j ∈ univ.erase i, e (flip σ j) :=
      (mul_prod_erase _ (fun j => e (flip σ j)) (mem_univ i)).symm
    have hn := nz (hx i)
    rw [h,move,map_mul,map_prod]
    cases hv : σ i
    · simp [twist,e,flip,hv]
    · simp [twist,e,flip,hv]
      field_simp
  have hc (a : ℕ) : e (C (a:ℤ)) = (a:ℂ) := by simp [e]
  have he : e (factor p K N t σ) = z * (↑(N ^ q K t) - mix p t σ x) := by
    rw [factor,map_sub,map_mul,map_prod,_root_.map_sum,mul_sub,hc]
    congr 1
    · exact mul_comm _ z
    · rw [mix,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [map_mul,hm,hc]
      ring
  change ‖e (factor p K N t σ)‖ = _
  rw [he,norm_mul,hz,one_mul]

lemma factor_ne (h : Controls p K W) (hN : 2*W ≤ N) (ht : t < T K) (σ : ι → Bool)
    {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    atTorus (factor p K N t σ) x ≠ 0 := by
  rw [← norm_ne_zero_iff, factor_norm _ _ _ _ _ hx,norm_ne_zero_iff]
  apply sub_ne_zero.mpr
  intro he
  have hb : ‖mix p t σ x‖ ≤ (↑(∑ i, amount p t σ i):ℝ) := by
    unfold mix
    refine (norm_sum_le _ _).trans ?_
    have hn (i : ι) : ‖twist (σ i) (x i)‖ = 1 := by cases h' : σ i <;> simp [twist,hx]
    simp [hn]
  rw [←he,Complex.norm_natCast] at hb
  exact (smooth_bound h hN ht σ).not_ge (by exact_mod_cast hb)

lemma poly_ne (h : Controls p K W) (hN : 2*W ≤ N)
    {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    atTorus (poly p K N) x ≠ 0 := by
  let e := eval₂Hom (Int.castRingHom ℂ) x
  change e (∏ t ∈ range (T K), ∏ σ, factor p K N t σ) ≠ 0
  rw [map_prod]
  apply prod_ne_zero_iff.mpr
  intro t ht
  rw [map_prod]
  exact prod_ne_zero_iff.mpr (fun σ _ => factor_ne h hN (mem_range.mp ht) σ hx)

variable [Fintype κ]

lemma wave_step (e : Bool) (v : Vec κ) (x : κ → U) :
    wave (step e • v) x = twist e (wave v x) := by
  have he : linear (step e • v) x = step e • linear v x := by
    unfold linear
    rw [smul_sum]
    exact sum_congr rfl (fun j _ => by rw [Pi.smul_apply,smul_smul]; rfl)
  unfold wave
  rw [he,root_mul]
  cases e <;> simp [step,twist]

lemma mix_eq (p : Labels ι) (t : ℕ) (σ : ι → Bool) (A : Columns κ ι) (x : κ → U) :
    mix p t σ (output A x) = signal (amount p t σ) (columns A σ) x := by
  unfold mix signal columns
  simp_rw [wave_step]
  rfl

lemma log_poly (h : Controls p K W) (hN : 2*W ≤ N) (A : Columns κ ι) (x : κ → U) :
    Real.log ‖atTorus (poly p K N) (output A x)‖ =
      ∑ t ∈ range (T K), ∑ σ, sample (amount p t σ) (columns A σ) (N ^ q K t) x := by
  let e := eval₂Hom (Int.castRingHom ℂ) (output A x)
  have hn (t) (ht : t ∈ range (T K)) (σ) (_ : σ ∈ univ) :
      ‖e (factor p K N t σ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (factor_ne h hN (mem_range.mp ht) σ (fun _ => root_norm _))
  have hp (t) (ht : t ∈ range (T K)) : ‖∏ σ,e (factor p K N t σ)‖ ≠ 0 := by
    rw [norm_prod]
    exact prod_ne_zero_iff.mpr (hn t ht)
  change Real.log ‖e (∏ t ∈ range (T K), ∏ σ, factor p K N t σ)‖ = _
  simp only [map_prod]
  rw [norm_prod,Real.log_prod hp]
  refine sum_congr rfl (fun t ht => ?_)
  rw [norm_prod,Real.log_prod (hn t ht)]
  refine sum_congr rfl (fun σ _ => ?_)
  change Real.log ‖atTorus (factor p K N t σ) (output A x)‖ = _
  rw [factor_norm _ _ _ _ _ (x:=output A x) (fun _ => root_norm _),mix_eq]
  rfl

lemma poly_measure (h : Controls p K W) (hN : 2*W ≤ N) (A : Columns κ ι) :
    matrixMeasure (poly p K N) A =
      ∑ t ∈ range (T K), ∑ σ, value (amount p t σ) (columns A σ) (N ^ q K t) := by
  have hi (t) (ht : t ∈ range (T K)) (σ) (_ : σ ∈ univ) :=
    sample_integrable (columns A σ) (smooth_bound h hN (mem_range.mp ht) σ)
  unfold matrixMeasure
  simp_rw [log_poly h hN]
  rw [integral_finsetSum _ (fun t ht => integrable_finsetSum _ (hi t ht))]
  exact sum_congr rfl (fun t ht => integral_finsetSum _ (hi t ht))

end Smyth.Spec
