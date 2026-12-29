import Smyth.Length.Series

/-! # Strict decrease forced by a new nonnegative relation -/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
open Smyth.Limits Smyth.Limits.RelSpace
namespace Smyth.Length

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


variable {A : MatrixAt k r} {B : MatrixAt k s} {d : ℕ}

def visits (f : Fin d → Fin k) := signed (fun _ => false) f

lemma visits_apply (f : Fin d → Fin k) (i) : visits f i = count f i := by
  simp [visits,signed,Spec.step]

lemma visits_hit (A : MatrixAt k r) (f : Fin d → Fin k) :
    Hit A (visits f) ↔ ∑ j, A (f j) = 0 := by
  simp [Hit,visits,signed_map,Spec.step]

lemma realize {v : V k} (hv : ∀ i, 0 ≤ v i) : ∃ f : Fin (len v) → Fin k, visits f = v := by
  obtain ⟨σ,f,h⟩ := words_surject v
  refine ⟨f,?_⟩
  funext i
  have hi := congrFun h i
  have hh := hv i
  rw [visits_apply]
  simp only [signed,Spec.step] at hi
  split at hi <;> simp only [neg_mul,one_mul] at hi <;> omega

def reward (A : MatrixAt k r) (f : Fin d → Fin k) : ℝ :=
  if Hit A (visits f) then 1 / (d:ℝ) / k^d else 0

lemma coeff_eq (A : MatrixAt k r) (d : ℕ) :
    coefficient A d = ∑ f : Fin d → Fin k, reward A f := by
  unfold coefficient active
  apply Finset.sum_congr rfl
  intro f _
  simp [reward,visits_hit]

lemma mono_reward (hs : ∀ x, Hit A x → Hit B x) (f : Fin d → Fin k) :
    reward A f ≤ reward B f := by
  unfold reward
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (hs _ h)).elim
  · positivity
  · exact le_rfl

lemma mono_coeff (hs : ∀ x, Hit A x → Hit B x) (d : ℕ) :
    coefficient A d ≤ coefficient B d := by
  rw [coeff_eq,coeff_eq]
  exact Finset.sum_le_sum (fun f _ => mono_reward hs f)

theorem strict_coeff (hk : 0 < k) (hs : ∀ x, Hit A x → Hit B x)
    {v : V k} (hv : ∀ i, 0 ≤ v i) (ha : ¬Hit A v) (hb : Hit B v) :
    coefficient A (len v) < coefficient B (len v) := by
  have h0 : 0 < len v := Nat.pos_of_ne_zero (fun h => ha (by rw [len_eq_zero.mp h];simp))
  obtain ⟨f,hf⟩ := realize hv
  rw [coeff_eq,coeff_eq]
  refine Finset.sum_lt_sum (fun f _ => mono_reward hs f) ⟨f,mem_univ _,?_⟩
  rw [reward,reward,hf,if_neg ha,if_pos hb]
  positivity

theorem compare (hk : 0 < k) (hs : ∀ x, Hit A x → Hit B x)
    (ha : Proper (form k) A) (hb : Proper (form k) B) (d : ℕ) :
    coefficient B d - coefficient A d ≤ matrixMeasure (form k) A - matrixMeasure (form k) B := by
  have he : ∀ᶠ t : ℝ in 𝓝[<] 1,
      t^d * (coefficient B d - coefficient A d) ≤ radial A t - radial B t := by
    have hu : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hu] with t ht
    have hh := (generating B hk ht.1.le ht.2).sub (generating A hk ht.1.le ht.2)
    rw [sub_sub_sub_cancel_left] at hh
    rw [mul_sub,← hh.tsum_eq]
    exact hh.summable.le_tsum d (fun i _ =>
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (mono_coeff hs i) (pow_nonneg ht.1.le _)))
  have hl : Tendsto (fun t : ℝ => t^d * (coefficient B d - coefficient A d)) (𝓝[<] 1)
      (𝓝 (coefficient B d - coefficient A d)) := by
    have hu : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hu.pow d).mul
      (tendsto_const_nhds (x:=coefficient B d - coefficient A d))
  exact le_of_tendsto_of_tendsto hl ((endpoint hk ha).sub (endpoint hk hb)) he

theorem top_coeff (d k : ℕ) : coefficient (origin k).chart d = 0 := by
  rw [coeff_eq]
  apply Finset.sum_eq_zero
  intro f _
  unfold reward
  split
  · rename_i h
    have e : visits f = 0 := (hit_chart _ _).mp h
    have hd : d = 0 := (signed_len (fun _ => false) f).symm.trans (len_eq_zero.mpr e)
    simp [hd]
  · rfl

theorem top_value (hk : 0 < k) : readAt (form k) (origin k) = Real.log k := by
  have he : ∀ᶠ t : ℝ in 𝓝[<] 1, radial (origin k).chart t = Real.log k := by
    have hu : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hu] with t ht
    have hh := (generating (origin k).chart hk ht.1.le ht.2).tsum_eq
    simp [top_coeff] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  exact tendsto_nhds_unique (endpoint hk (proper_chart (origin k) (by rwa [origin_dim])))
    (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

end Smyth.Length
