import Smyth.Torus
import Mathlib.Tactic.Module

/-! # Two-coordinate images of monomial maps. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Smyth.Many

variable {κ : Type} [Fintype κ]


def linear (u : κ → ℤ) (x : κ → U) : U := ∑ i, u i • x i

def pair (u v : κ → ℤ) (x : κ → U) : Plane := (linear u x,linear v x)

def ray (a b : ℤ) (t : U) : Plane := (a • t,b • t)

lemma linear_add (u : κ → ℤ) (x y : κ → U) : linear u (x+y) = linear u x + linear u y := by
  simp [linear,smul_add,Finset.sum_add_distrib]

lemma pair_add (u v : κ → ℤ) (x y : κ → U) :
    pair u v (x+y) = pair u v x + pair u v y := by
  simp [pair,linear_add,Prod.mk_add_mk]

lemma ray_add (a b : ℤ) (x y : U) : ray a b (x+y) = ray a b x + ray a b y := by
  simp [ray,smul_add,Prod.mk_add_mk]

@[fun_prop] lemma cont_pair (u v : κ → ℤ) : Continuous (pair u v) := by
  unfold pair linear
  fun_prop

@[fun_prop] lemma cont_ray (a b : ℤ) : Continuous (ray a b) := by
  unfold ray
  fun_prop

lemma on_single [DecidableEq κ] (u : κ → ℤ) (i : κ) (a : U) :
    linear u (Pi.single i a) = u i • a := by
  rw [linear,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

lemma ray_reverse (a b : ℤ) : Set.range (ray (-a) (-b)) = Set.range (ray a b) := by
  ext z
  constructor <;> rintro ⟨x,rfl⟩ <;> exact ⟨-x,by simp [ray]⟩

lemma ray_le {a b c d : ℤ} (ha : a ≠ 0) (e : a*d = c*b) :
    Set.range (ray c d) ⊆ Set.range (ray a b) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := divide ha x
  refine ⟨c • y,?_⟩
  simp only [ray,Prod.mk.injEq,smul_smul]
  exact ⟨by rw [mul_comm a c],by rw [mul_comm b c,←e,mul_comm a d]⟩

lemma line_of_minor_zero (u v : κ → ℤ) (i : κ) (hi : u i ≠ 0)
    (h : ∀ j, u i * v j = u j * v i) :
    Set.range (pair u v) = Set.range (ray (u i) (v i)) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    choose y hy using fun j => divide hi (x j)
    refine ⟨linear u y,?_⟩
    have e : x = fun j => u i • y j := funext (fun j => (hy j).symm)
    rw [e]
    simp only [pair,linear,ray,Prod.mk.injEq,Finset.smul_sum,smul_smul]
    constructor
    · exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm])
    · exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm (v i),← h j,mul_comm])
  · rintro _ ⟨x,rfl⟩
    exact ⟨Pi.single i x,by simp [pair,on_single,ray]⟩

lemma plane_of_minor_ne (u v : κ → ℤ) (i j : κ) (h : u i * v j ≠ u j * v i) :
    Set.range (pair u v) = Set.univ := by
  classical
  rw [Set.eq_univ_iff_forall]
  rintro ⟨x,y⟩
  obtain ⟨s,rfl⟩ := divide (sub_ne_zero.mpr h) x
  obtain ⟨t,rfl⟩ := divide (sub_ne_zero.mpr h) y
  refine ⟨Pi.single i (v j • s - u j • t) + Pi.single j (u i • t - v i • s),?_⟩
  simp only [pair,linear_add,on_single,Prod.mk.injEq]
  constructor <;> module

lemma line_on_axis (v : κ → ℤ) (i : κ) (hi : v i ≠ 0) :
    Set.range (pair 0 v) = Set.range (ray 0 1) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨linear v x,by simp [ray,pair,linear]⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := divide hi x
    exact ⟨Pi.single i y,by simp [ray,pair,on_single]⟩

end Smyth.Many
