import Smyth.Levels.Step

/-! One polynomial for all coordinate sections of size at most d. -/
noncomputable section
open Smyth.Many Smyth.Spec.Family Smyth.Spec.Chart Finset MvPolynomial MeasureTheory
open scoped Classical
namespace Smyth.Spec.Levels
variable {ι κ ρ : Type} [Fintype ι] {d : ℕ}

abbrev Sections (ι : Type) (d : ℕ) := { j : Finset ι // j.card ≤ d }
abbrev Axes (j : Sections ι d) := Coord j.val
abbrev Phase (ι : Type) [Fintype ι] (d : ℕ) := Schedule (Axes (ι:=ι) (d:=d))

def maps (A : Columns κ ι) (d : ℕ) : Maps (Axes (ι:=ι) (d:=d)) κ :=
  fun j => sectionMap A j.val

def proj (s : Phase ι d) (j : Sections ι d) : MvPolynomial ι ℤ :=
  rename (fun i : Axes j => i.val)
    (poly (part s.p j) (caps (Axes (ι:=ι) (d:=d))) s.N)

def product (s : Phase ι d) := ∏ j, proj s j

lemma proj_ne (s : Phase ι d) (j : Sections ι d) {x : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    atTorus (proj s j) x ≠ 0 := by
  unfold proj atTorus
  rw [eval₂_rename]
  exact poly_ne (s.h j) s.dom (fun i => hx _)

lemma no_zeros (s : Phase ι d) (x : ι → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    atTorus (product s) x ≠ 0 := by
  let e := eval₂Hom (Int.castRingHom ℂ) x
  change e (∏ j, proj s j) ≠ 0
  rw [map_prod]
  exact prod_ne_zero_iff.mpr (fun j _ => proj_ne s j hx)

lemma full (s : Phase ι d) (hd : 1 ≤ d) : Full (product s) := by
  apply full_of_width
  intro i
  let j : Sections ι d := ⟨{i},by simpa using hd⟩
  let K := caps (Axes (ι:=ι) (d:=d))
  let F := factor (part s.p j) K s.N 0 (fun _ => false)
  have hd' : F ∣ poly (part s.p j) K s.N := positive_factor _ _ _
  have hr : rename (fun l : Axes j => l.val) F ∣ product s := by
    apply dvd_trans _ (dvd_prod_of_mem (proj s) (mem_univ j))
    exact map_dvd _ hd'
  have he : rename (fun l : Axes j => l.val) F =
      C (↑(s.N ^ q K 0):ℤ) - C (1:ℤ) * X i := by
    have he' : F = C (↑(s.N ^ q K 0):ℤ) - ∑ l : Axes j, X l := by
      simp [F,factor,flip,move,amount]
    rw [he',map_sub,rename_C,_root_.map_sum,map_one,one_mul]
    simp only [rename_X]
    rw [←sum_subtype j.val (p:=(· ∈ j.val)) (fun _ => Iff.rfl) (fun l => (X l : MvPolynomial ι ℤ))]
    simp [j]
  rw [he] at hr
  obtain ⟨Z,hz⟩ := hr
  have hne : Z ≠ 0 := by
    intro hzero
    have hh := no_zeros s (fun _ => 1) (fun _ => norm_one)
    rw [hz,hzero,mul_zero,atTorus,eval₂_zero] at hh
    exact hh rfl
  rw [hz]
  have hp : 0 < s.N := by have := s.large;omega
  exact width_factor _ hne _ (by positivity) one_ne_zero

variable [Fintype κ] [Fintype ρ]
local instance : IsProbabilityMeasure (volume : Measure U) := ⟨UnitAddCircle.measure_univ⟩

lemma measure (s : Phase ι d) (A : Columns κ ι) :
    matrixMeasure (product s) A = result (maps A d) s.p (fun _ => 1)
      (caps (Axes (ι:=ι) (d:=d))) s.N := by
  let f (i : Sections ι d) (x : κ → U) :=
    Real.log ‖atTorus (poly (part s.p i) (caps (Axes (ι:=ι) (d:=d))) s.N)
      (output (maps A d i) x)‖
  have he (x : κ → U) : Real.log ‖atTorus (product s) (output A x)‖ = ∑ i, f i x := by
    let e := eval₂Hom (Int.castRingHom ℂ) (output A x)
    change Real.log ‖e (∏ i, proj s i)‖ = _
    have hne (i) (_ : i ∈ univ) : ‖e (proj s i)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (proj_ne s i (fun _ => root_norm _))
    rw [map_prod,norm_prod,Real.log_prod hne]
    apply sum_congr rfl
    intro i _
    change Real.log ‖atTorus (proj s i) (output A x)‖ = _
    unfold proj atTorus
    rw [eval₂_rename]
    rfl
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

theorem advance (s : Phase ι (d+1)) {A : Columns κ ι} {B : Columns ρ ι}
    (h : Agree A B d) (he : matrixMeasure (product s) A = matrixMeasure (product s) B) :
    Agree A B (d+1) := by
  rw [measure,measure] at he
  have hs := step_measure s (A:=maps A (d+1)) (B:=maps B (d+1))
    (fun j => disjoint_or_same h j.property) he
  exact agree_iff.mpr (fun S hS => hs ⟨S,hS⟩)

end Smyth.Spec.Levels
