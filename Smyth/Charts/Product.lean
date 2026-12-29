import Smyth.Charts.Multiple
import Mathlib.Algebra.MvPolynomial.Monad
/-! One ordinary polynomial for a chart specified by r test columns. -/
noncomputable section
open Smyth.Many Smyth.Spec.Family Finset MeasureTheory MvPolynomial
open scoped Classical
namespace Smyth.Spec.Chart
variable {k r : ℕ} {κ : Type}

abbrev Slot (k : ℕ) := Fin k ⊕ Fin k

def Axis (r : ℕ) : Slot k → Type
  | .inl _ => Unit
  | .inr _ => Option (Fin r)

instance axisFinite (r : ℕ) : ∀ i : Slot k, Fintype (Axis r i)
  | .inl _ => inferInstanceAs (Fintype Unit)
  | .inr _ => inferInstanceAs (Fintype (Option (Fin r)))

def components (A : Mat κ k) (H : Frame k r) : Maps (Axis (k:=k) r) κ
  | .inl j => fun _ => A j
  | .inr j => view A H j

def varImage (H : Frame k r) : (i : Slot k) → Axis r i → MvPolynomial (Fin k) ℤ
  | .inl j => fun _ => X j
  | .inr j => fun i =>
    (show Option (Fin r) from i).elim (X j) (fun a => ∏ b, X b ^ H a b)

lemma all_thin {A : Mat κ k} {H : Frame k r} (hi : Independent A H) :
    ∀ i, Thin (components A H i) := by
  intro i
  cases i with
  | inr j => exact thin_view hi j
  | inl j =>
    change Thin (fun _ : Unit => A j)
    intro x y _ _ hx
    have hne : x () ≠ 0 := fun hz => hx (funext (fun a => by cases a;exact hz))
    refine ⟨y (),x (),hne,?_⟩
    funext u
    cases u
    exact mul_comm _ _

lemma vars_norm (H : Frame k r) {x : Fin k → ℂ} (h : ∀ j, ‖x j‖ = 1)
    (i : Slot k) (u : Axis r i) :
    ‖atTorus (varImage H i u) x‖ = 1 := by
  cases i with
  | inl j => simp [varImage,atTorus,h]
  | inr j =>
    change Option (Fin r) at u
    cases u with
    | none => simp [varImage,atTorus,h]
    | some a =>
      let e := eval₂Hom (Int.castRingHom ℂ) x
      change ‖e (∏ b, X b ^ H a b)‖ = 1
      rw [map_prod,norm_prod]
      exact prod_eq_one (fun b _ => by simp [e,h])

abbrev Plan (k r : ℕ) := Schedule (Axis (k:=k) r)

def chartFactor (s : Plan k r) (H : Frame k r) (i : Slot k) :=
  bind₁ (varImage H i) (poly (part s.p i) (caps (Axis (k:=k) r)) s.N)

def product (s : Plan k r) (H : Frame k r) := ∏ i, chartFactor s H i

lemma chartFactor_ne (s : Plan k r) (H : Frame k r) (i : Slot k)
    {x : Fin k → ℂ} (hx : ∀ j, ‖x j‖ = 1) : atTorus (chartFactor s H i) x ≠ 0 := by
  change eval₂Hom (Int.castRingHom ℂ) x (bind₁ _ _) ≠ 0
  rw [eval₂Hom_bind₁]
  exact poly_ne (s.h i) s.dom (vars_norm H hx i)

theorem product_ne (s : Plan k r) (H : Frame k r)
    (x : Fin k → ℂ) (hx : ∀ j, ‖x j‖ = 1) : atTorus (product s H) x ≠ 0 := by
  let e := eval₂Hom (Int.castRingHom ℂ) x
  change e (∏ i, chartFactor s H i) ≠ 0
  rw [map_prod]
  exact prod_ne_zero_iff.mpr (fun i _ => chartFactor_ne s H i hx)

theorem product_full (s : Plan k r) (H : Frame k r) : Full (product s H) := by
  apply full_of_width
  intro j
  let i : Slot k := .inl j
  let K := caps (Axis (k:=k) r)
  let F := factor (part s.p i) K s.N 0 (fun _ => false)
  have hd : F ∣ poly (part s.p i) K s.N := positive_factor _ _ _
  have hb : bind₁ (varImage H i) F ∣ product s H := by
    apply dvd_trans _ (dvd_prod_of_mem (chartFactor s H) (mem_univ i))
    exact map_dvd (bind₁ (varImage H i)) hd
  have he : bind₁ (varImage H i) F = C (↑(s.N ^ q K 0):ℤ) - C (1:ℤ) * X j := by
    have he' : F = C (↑(s.N ^ q K 0):ℤ) - ∑ l : Axis r i, X l := by
      simp [F,factor,flip,move,amount]
    rw [he',map_sub,bind₁_C_right,_root_.map_sum,map_one,one_mul]
    simp only [bind₁_X_right]
    change _ - (∑ _ : Unit, X j) = _
    simp
  rw [he] at hb
  obtain ⟨Z,hz⟩ := hb
  have hne : Z ≠ 0 := by
    intro hzero
    have hh := product_ne s H (fun _ => 1) (fun _ => norm_one)
    rw [hz,hzero,mul_zero,atTorus,eval₂_zero] at hh
    exact hh rfl
  rw [hz]
  have hp : 0 < s.N := by have := s.large;omega
  exact width_factor _ hne _ (by positivity) one_ne_zero

variable [Fintype κ]
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

lemma wave_int (a : ℤ) (v : Vec κ) (x : κ → U) :
    wave (a • v) x = (wave v x)^a := by
  have he : linear (a • v) x = a • linear v x := by
    unfold linear
    rw [smul_sum]
    exact sum_congr rfl (fun j _ => by rw [Pi.smul_apply,smul_smul]; rfl)
  unfold wave
  rw [he,root_mul]

lemma vars_value (A : Mat κ k) (H : Frame k r) (x : κ → U) (i : Slot k) (u : Axis r i) :
    atTorus (varImage H i u) (output A x) = output (components A H i) x u := by
  cases i with
  | inl j => exact eval₂_X _ _ _
  | inr j =>
    change Option (Fin r) at u
    cases u with
    | none => exact eval₂_X _ _ _
    | some a =>
      let e := eval₂Hom (Int.castRingHom ℂ) (output A x)
      change e (∏ b, X b ^ H a b) = wave (∑ b, (H a b:ℤ) • A b) x
      rw [map_prod,wave_sum]
      apply prod_congr rfl
      intro b _
      rw [map_pow,wave_int,zpow_natCast]
      exact congrArg (· ^ H a b) (eval₂_X (Int.castRingHom ℂ) (output A x) b)

lemma chart_value (s : Plan k r) (H : Frame k r) (i : Slot k) (A : Mat κ k) (x : κ → U) :
    atTorus (chartFactor s H i) (output A x) =
      atTorus (poly (part s.p i) (caps (Axis (k:=k) r)) s.N) (output (components A H i) x) := by
  change eval₂Hom (Int.castRingHom ℂ) (output A x) (bind₁ _ _) = _
  rw [eval₂Hom_bind₁]
  have he : (fun u => eval₂Hom (Int.castRingHom ℂ) (output A x) (varImage H i u)) =
      output (components A H i) x := funext (vars_value A H x i)
  rw [he]; rfl

theorem chart_measure (s : Plan k r) (H : Frame k r) (A : Mat κ k) :
    matrixMeasure (product s H) A = result (components A H) s.p (fun _ => 1)
      (caps (Axis (k:=k) r)) s.N := by
  let f (i : Slot k) (x : κ → U) :=
    Real.log ‖atTorus (poly (part s.p i) (caps (Axis (k:=k) r)) s.N) (output (components A H i) x)‖
  have he (x : κ → U) : Real.log ‖atTorus (product s H) (output A x)‖ = ∑ i, f i x := by
    let e := eval₂Hom (Int.castRingHom ℂ) (output A x)
    change Real.log ‖e (∏ i, chartFactor s H i)‖ = _
    have hne (i) (_ : i ∈ univ) : ‖e (chartFactor s H i)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (chartFactor_ne s H i (fun _ => root_norm _))
    rw [map_prod,norm_prod,Real.log_prod hne]
    exact sum_congr rfl (fun i _ => congrArg (fun z : ℂ => Real.log ‖z‖) (chart_value s H i A x))
  unfold matrixMeasure
  simp_rw [he]
  unfold result matrixMeasure
  simp only [pow_one]
  apply integral_finsetSum
  intro i _
  unfold f
  simp_rw [log_poly (s.h i) s.dom]
  exact integrable_finsetSum _ (fun t ht => integrable_finsetSum _
    (fun σ _ => sample_integrable _ (smooth_bound (s.h i) s.dom (mem_range.mp ht) σ)))

end Smyth.Spec.Chart
