import Smyth.Shapes
import Smyth.Marker
/-!
# The exact fractional rate of one projected factor
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

variable {κ : Type} [Fintype κ]


local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

def sign (e : Bool) (a : ℤ) := if e then -a else a

def twist (e : Bool) (z : ℂ) := if e then z⁻¹ else z

def integrand (p : ℕ) (e : Bool) (x : Plane) : ℝ :=
  Real.log ‖Smyth.coeff (2*p) p (root x.1) (twist e (root x.2))‖

lemma twist_norm (e : Bool) (x : U) : ‖twist e (root x)‖ = 1 := by
  cases e <;> simp [twist]

lemma cont_integrand {p : ℕ} (hp : Nat.Prime p) (e : Bool) : Continuous (integrand p e) := by
  have hm (x : Plane) : ‖Smyth.coeff (2*p) p (root x.1) (twist e (root x.2))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (coeff_ne (step hp) (root_norm _).le (twist_norm _ _).le)
  unfold integrand
  apply Continuous.log _ hm
  have ht : Continuous (fun x : Plane => twist e (root x.2)) := by
    cases e
    · exact root_cont.comp continuous_snd
    · exact (root_cont.comp continuous_snd).inv₀ (fun x => nz (root_norm _))
  exact (continuous_const.sub ((root_cont.comp continuous_fst).add
    (continuous_const.mul ht))).norm

lemma ray_avg (p : ℕ) (e : Bool) (a b : ℤ) :
    (∫ x, integrand p e (ray a b x)) = avg (dir (2*p) p a (sign e b)) := by
  rw [← one_avg]
  congr 1
  ext t
  cases e <;> simp [integrand,ray,root_mul,sign,twist,dir,zpow_neg]

lemma disk_slice {p : ℕ} (hp : Nat.Prime p) (x : U) (e : Bool) :
    (∫ y : U, integrand p e (x,y)) = Real.log ‖Smyth.coeff (2*p) p (root x) 0‖ := by
  let f := Smyth.coeff (2*p) p (root x)
  have h : avg f = Real.log ‖f 0‖ := by
    apply avg_disk
    · intro z _
      unfold f Smyth.coeff
      fun_prop
    · exact fun z hz => coeff_ne (step hp) (root_norm _).le hz
  cases e
  · exact (one_avg f).trans h
  · exact (one_avg (fun y => f y⁻¹)).trans ((avg_inv f).trans h)

lemma plane_avg {p : ℕ} (hp : Nat.Prime p) (e : Bool) :
    (∫ x, integrand p e x) = Real.log (↑(2*p):ℝ) := by
  have hi : Integrable (integrand p e) :=
    (cont_integrand hp e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [disk_slice hp]
  let f (z : ℂ) := Smyth.coeff (2*p) p z 0
  have he := avg_disk (f:=f) (by intro z _; unfold f Smyth.coeff;fun_prop)
    (fun z hz => coeff_ne (step hp) hz (by simp))
  refine (one_avg f).trans (he.trans ?_)
  simp [f,Smyth.coeff]

def pairLog (p : ℕ) (e : Bool) (u v : κ → ℤ) : ℝ :=
  ∫ x, integrand p e (pair u v x)

lemma same_pairLog {ρ : Type} [Fintype ρ] {u v : κ → ℤ} {w y : ρ → ℤ} {p : ℕ}
    (hp : Nat.Prime p) (e : Bool)
    (h : Set.range (pair u v) = Set.range (pair w y)) :
    pairLog p e u v = pairLog p e w y :=
  same_image _ _ (cont_pair u v) (cont_pair w y) (pair_add u v) (pair_add w y)
    h (cont_integrand hp e)

lemma projected_rate {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (e : Bool) {u v : κ → ℤ} {d : Shape} (hd : Shows u v d) :
    ∃ n : ℕ, Rate q (Real.exp (pairLog p e u v))
      (n + if p = q then d.bit e else 0) := by
  have hr (a b : ℤ) (h : Set.range (pair u v) = Set.range (ray a b)) :
      Real.exp (pairLog p e u v) = measuredFactor p a (sign e b) := by
    rw [pairLog, same_image _ _ (cont_pair u v) (cont_ray a b) (pair_add u v)
      (ray_add a b) h (cont_integrand hp e),ray_avg]
    rfl
  cases d with
  | slope a b ha =>
    rw [hr a b hd.image]
    exact detect hp hq a (sign e b)
  | vertical b =>
    rw [hr 0 (if b then 1 else 0) hd.image]
    simpa [Shape.bit,weight] using detect hp hq 0 (sign e (if b then 1 else 0))
  | plane =>
    have h : Set.range (pair u v) = Set.range (id : Plane → Plane) :=
      hd.image.trans (Set.range_id.symm)
    have : IsAddHaarMeasure (volume : Measure Plane) := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have : IsProbabilityMeasure (volume : Measure Plane) := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have he : pairLog p e u v = Real.log (↑(2*p):ℝ) :=
      (same_image _ _ (cont_pair u v) continuous_id (pair_add u v)
        (fun _ _ => rfl) h (cont_integrand hp e)).trans (plane_avg hp e)
    have hn : 0 < 2*p := by have := hp.pos; omega
    rw [he,Real.exp_log (by exact_mod_cast hn)]
    exact ⟨padicValNat q (2*p),by simpa [Shape.bit] using Rate.nat hn q⟩

end Smyth.Many
