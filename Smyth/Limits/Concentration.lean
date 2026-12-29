import Smyth.Limits.Overlaps

/-!
# Small values of exponential sums on arbitrary tori

A difference of two translates cancels one frequency. A set of translations
chosen using another frequency keeps its coefficient large after rescaling.
Iteration gives a uniform bound in the frequencies and the dimension.
-/
noncomputable section
open Smyth.Many Smyth.Spec MeasureTheory MeasureTheory.Measure Filter Finset
open scoped Classical Topology ComplexConjugate
namespace Smyth.Limits

local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

variable {k r s : ℕ}


def exponent : ℕ → ℕ
| 0 => 1
| d+1 => 2 * exponent d + 1

def radius (d N : ℕ) : ℝ := 1/(2*(N:ℝ))^exponent d

lemma radius_le {N : ℕ} (hn : 0 < N) (d : ℕ) : radius d N ≤ 1 := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))

lemma scale_radius {N : ℕ} (hn : 0 < N) (d : ℕ) :
    2 * (N:ℝ) * radius (d+1) N ≤ radius d (N*N) := by
  rw [radius,radius,exponent,pow_succ,pow_mul,Nat.cast_mul,
    show 2*(N:ℝ) * (1 / (((2*N)^2)^exponent d * (2*N))) = 1 / ((2*N)^2)^exponent d
      by field_simp]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

abbrev Frequency (r : ℕ) := Fin r → ℤ

def trig (S : Finset (Frequency r)) (c : Frequency r → ℂ) (x : Torus r) :=
  ∑ i ∈ S, c i * wave i x

@[fun_prop] lemma trig_cont (S : Finset (Frequency r)) (c : Frequency r → ℂ) :
    Continuous (trig S c) := by unfold trig;fun_prop

def sublevel (f : Torus r → ℂ) (t : ℝ) : Set (Torus r) := {x | ‖f x‖ < t}

def variation (c : Frequency r → ℂ) (w : Frequency r) (N : ℕ) (a b : Torus r)
    (v : Frequency r) :=
  (N:ℂ) * c v * (wave w b * wave v a - wave w a * wave v b)

variable {S : Finset (Frequency r)} {c : Frequency r → ℂ}
    {v w : Frequency r} {a b : Torus r} {N : ℕ}

lemma large_coefficient (hv : 1 ≤ ‖c v‖)
    (h : 1 ≤ (N:ℝ)*‖wave (v-w) a - wave (v-w) b‖) :
    1 ≤ ‖variation c w N a b v‖ := by
  have e (x : Torus r) : wave v x = wave (v-w) x * wave w x := by
    rw [← wave_add,sub_add_cancel]
  have hh : wave w b * wave v a - wave w a * wave v b =
      wave w a * wave w b * (wave (v-w) a - wave (v-w) b) := by
    rw [e a,e b];ring
  rw [variation,hh,norm_mul,norm_mul,norm_natCast,norm_mul,norm_mul,wave_norm,wave_norm,
    one_mul,one_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hv)
    (norm_nonneg _))

lemma difference (hw : w ∈ S) (N : ℕ) (c : Frequency r → ℂ) (a b x : Torus r) :
    trig (S.erase w) (variation c w N a b) x =
      (N:ℂ) * (wave w b * trig S c (x+a) - wave w a * trig S c (x+b)) := by
  have hz : variation c w N a b w * wave w x = 0 := by unfold variation;ring
  unfold trig
  rw [sum_erase_eq_sub hw,hz,sub_zero]
  simp only [mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [variation,wave_shift,wave_shift]
  ring

lemma small_difference (hw : w ∈ S) (hn : 0 < N) {d : ℕ} {x : Torus r}
    (ha : ‖trig S c (x+a)‖ < radius (d+1) N) (hb : ‖trig S c (x+b)‖ < radius (d+1) N) :
    ‖trig (S.erase w) (variation c w N a b) x‖ < radius d (N*N) := by
  rw [difference hw,norm_mul,norm_natCast]
  refine lt_of_lt_of_le ?_ (scale_radius hn d)
  rw [mul_comm 2,mul_assoc,two_mul]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [norm_mul,norm_mul,wave_norm,wave_norm,one_mul,one_mul]
  exact add_lt_add ha hb

theorem small (d : ℕ) (hs : S.card ≤ d) (hv : v ∈ S) (hc : 1 ≤ ‖c v‖)
    (hn : 0 < N) :
    volume.real (sublevel (trig S c) (radius d N)) ≤ (d:ℝ)/N := by
  induction d generalizing S c N with
  | zero =>
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
    omega
  | succ d ih =>
    by_cases hh : ∃ w ∈ S, v ≠ w
    · obtain ⟨w,hw,hvw⟩ := hh
      obtain ⟨y,hy⟩ := separated hn (sub_ne_zero.mpr hvw)
      let E := sublevel (trig S c) (radius (d+1) N)
      let A := fun i => (fun x => x + y i) ⁻¹' E
      have hE : MeasurableSet E :=
        measurableSet_lt (trig_cont S c).norm.measurable measurable_const
      have ha (i) : MeasurableSet (A i) := hE.preimage (by fun_prop)
      have hv' (i) : volume.real (A i) = volume.real E := by
        rw [measureReal_def,measureReal_def]
        exact congrArg ENNReal.toReal ((measurePreserving_add_right volume (y i)).measure_preimage hE.nullMeasurableSet)
      rw [Nat.cast_succ]
      apply overlap_bound hn A ha hv' (by positivity)
      intro i j hij
      have he := ih (S:=S.erase w) (by rw [card_erase_of_mem hw];omega)
        (mem_erase.mpr ⟨hvw,hv⟩) (large_coefficient hc (hy i j hij)) (Nat.mul_pos hn hn)
      rw [Nat.cast_mul,← sq (N:ℝ)] at he
      refine le_trans (measureReal_mono ?_) he
      intro x hx
      exact small_difference (c:=c) (a:=y i) (b:=y j) (x:=x) (d:=d) hw hn hx.1 hx.2
    · have e : S = {v} := by
        ext w
        exact ⟨fun hw => mem_singleton.mpr (by by_contra h;exact hh ⟨w,hw,Ne.symm h⟩),
          fun hw => (mem_singleton.mp hw).symm ▸ hv⟩
      have hem : sublevel (trig S c) (radius (d+1) N) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x
        change ¬ ‖trig S c x‖ < _
        rw [e,trig,sum_singleton,norm_mul,wave_norm,mul_one]
        exact not_lt_of_ge ((radius_le hn _).trans hc)
      rw [hem,measureReal_empty]
      positivity

end Smyth.Limits
