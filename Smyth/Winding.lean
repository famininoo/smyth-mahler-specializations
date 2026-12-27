import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# A root count for a polynomial with a dominant coefficient

The only topological input is uniqueness of lifts along the exponential.
The residual logarithm need only be continuous along the circle.
-/

noncomputable section
open Polynomial Complex
open scoped Polynomial
namespace Smyth


def loop (t : ℝ) : ℂ := Complex.exp (t * I)

@[simp] lemma loop_norm (t : ℝ) : ‖loop t‖ = 1 := by simp [loop]

@[fun_prop] lemma loop_cont : Continuous loop := by unfold loop; fun_prop

@[simp] lemma loop_zero : loop 0 = 1 := by simp [loop]

@[simp] lemma loop_full : loop (2 * Real.pi) = 1 := by
  simp [loop,Complex.exp_two_pi_mul_I]

lemma loop_ne (t : ℝ) : loop t ≠ 0 := Complex.exp_ne_zero _

def Winds (F : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ g : ℝ → ℂ, Continuous g ∧ g (2 * Real.pi) = g 0 ∧
    ∀ t : ℝ, F (loop t) = loop t ^ n * Complex.exp (g t)

variable {F G : ℂ → ℂ} {n m : ℕ}

lemma Winds.unique (h : Winds F n) (k : Winds F m) : n = m := by
  obtain ⟨f,hf,ef,pf⟩ := h
  obtain ⟨g,hg,eg,pg⟩ := k
  let u (t : ℝ) := ((n:ℂ) * (t*I) + f t) - ((m:ℂ) * (t*I) + g t)
  have hu : Continuous u := by unfold u; fun_prop
  have he (t) : Complex.exp (u t) = 1 := by
    apply Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
    exact (pf t).symm.trans (pg t)
  have eq := Complex.isCoveringMap_exp.const_of_comp hu
    (fun a b => Subtype.ext ((he a).trans (he b).symm)) (2*Real.pi) 0
  simp only [u,ef,eg,ofReal_zero,zero_mul,mul_zero,zero_add] at eq
  have hn : (((2*Real.pi:ℝ):ℂ)*I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) I_ne_zero
  have hnm : (n:ℂ) = m := mul_right_cancel₀ hn (by linear_combination eq)
  exact_mod_cast hnm

lemma Winds.mul (h : Winds F n) (k : Winds G m) : Winds (fun z => F z * G z) (n+m) := by
  obtain ⟨f,hf,ef,pf⟩ := h
  obtain ⟨g,hg,eg,pg⟩ := k
  refine ⟨fun t => f t + g t,hf.add hg,by simp only [ef,eg],?_⟩
  intro t
  dsimp only
  rw [pf,pg,pow_add,Complex.exp_add]
  ring

lemma wind_const {c : ℂ} (hc : c ≠ 0) : Winds (fun _ => c) 0 :=
  ⟨fun _ => Complex.log c, continuous_const, rfl,fun _ => by
    rw [pow_zero,one_mul,Complex.exp_log hc]⟩

lemma wind_power (n : ℕ) : Winds (fun z => z ^ n) n :=
  ⟨fun _ => 0, continuous_const,rfl,fun _ => by rw [Complex.exp_zero,mul_one]⟩

lemma Winds.on_circle (h : Winds F n) (he : ∀ z : ℂ, ‖z‖ = 1 → F z = G z) :
    Winds G n := by
  obtain ⟨g,hg,eg,pg⟩ := h
  exact ⟨g,hg,eg,fun t => (he _ (loop_norm t)).symm.trans (pg t)⟩

lemma wind_small (w : ℂ → ℂ) (hc : Continuous fun t => w (loop t))
    (hw : ∀ z : ℂ, ‖z‖ = 1 → ‖w z‖ < 1) :
    Winds (fun z => 1 + w z) 0 := by
  have hs (t) : 1 + w (loop t) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (hw _ (loop_norm t))
  exact ⟨_,(continuous_const.add hc).clog hs,by simp,fun t => by
    simp only [Pi.add_apply,pow_zero,one_mul,Complex.exp_log (Complex.slitPlane_ne_zero (hs t))]⟩

lemma wind_factor_small {r : ℂ} (hr : ‖r‖ < 1) : Winds (fun z => z - r) 1 := by
  have h := wind_small (fun z => -r / z)
    (continuous_const.div loop_cont loop_ne) (fun z hz => by simpa [norm_div,hz])
  apply ((wind_power 1).mul h).on_circle
  intro z hz
  have hn := norm_ne_zero_iff.mp (hz ▸ one_ne_zero : ‖z‖ ≠ 0)
  field_simp
  ring

lemma wind_factor_large {r : ℂ} (hr : 1 < ‖r‖) : Winds (fun z => z - r) 0 := by
  have hn := norm_ne_zero_iff.mp (zero_lt_one.trans hr).ne'
  have h := wind_small (fun z => -z / r) (loop_cont.neg.div_const r) (fun z hz => by
    rw [norm_div,norm_neg,hz]
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ hr)
  apply ((wind_const (neg_ne_zero.mpr hn)).mul h).on_circle
  intro z _
  field_simp
  ring

def inside (s : Multiset ℂ) : ℕ := (s.filter (fun r => ‖r‖ < 1)).card

lemma wind_product (s : Multiset ℂ) (hs : ∀ r ∈ s, ‖r‖ ≠ 1) :
    Winds (fun z => (s.map (fun r => z-r)).prod) (inside s) := by
  induction s using Multiset.induction_on with
  | empty => simpa [inside] using (wind_const (one_ne_zero : (1:ℂ) ≠ 0))
  | cons r s ih =>
    have hk : ‖r‖ ≠ 1 := hs _ (Multiset.mem_cons_self _ _)
    have h := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    rcases lt_or_gt_of_ne hk with hr | hr
    · simpa [inside,hr,add_comm] using (wind_factor_small hr).mul h
    · simpa [inside,hr.not_gt] using (wind_factor_large hr).mul h

lemma count_inside (p : ℂ[X]) (hm : p.Monic) (h : Winds (fun z => p.eval z) n)
    (hs : ∀ r ∈ p.roots, ‖r‖ ≠ 1) :
    inside p.roots = n := by
  apply Winds.unique _ h
  exact (wind_product p.roots hs).on_circle (fun z _ =>
    ((IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm z).symm)

lemma Winds.no_zero (h : Winds F n) {z : ℂ} (hz : ‖z‖ = 1) : F z ≠ 0 := by
  have he : loop z.arg = z := by
    simpa [loop,hz] using Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨g,_,_,hg⟩ := h
  conv_lhs => rw [← he]
  rw [hg]
  exact mul_ne_zero (pow_ne_zero _ (loop_ne _)) (Complex.exp_ne_zero _)

end Smyth
