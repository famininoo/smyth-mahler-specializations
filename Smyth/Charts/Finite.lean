import Smyth.Charts.Sweep
import Smyth.Charts.Separation
import Mathlib.Algebra.Polynomial.Roots

/-!
A finite collection of full-dimensional ordinary integer polynomials
which jointly separates the saturated Hermite forms for every k.
-/
noncomputable section
open Smyth.Many Finset Polynomial
namespace Smyth.Spec.Chart

variable {k r s : ℕ} {A : Mat (Fin r) k} {B : Mat (Fin s) k}

def samples (k r : ℕ) := 2 * (r*(k-r)) + 1
abbrev Index (k : ℕ) := Σ r : Fin k, Fin (samples k r.val)

lemma choose_regular {D : ℕ} (P : ℤ[X]) (hP : P ≠ 0) (hd : P.natDegree < D) :
    ∃ t : Fin D, P.eval (↑(t.val+1):ℤ) ≠ 0 := by
  let f : Fin D → ℤ := fun t => (↑(t.val+1):ℤ)
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    exact Fin.ext (by omega)
  let Z := univ.image f
  have hz : Z.card = D := by rw [show Z = univ.image f from rfl,
    card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  by_contra! h
  have hs : Z.val ⊆ P.roots := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ Z from hx)
    exact (Polynomial.mem_roots hP).mpr (h i)
  exact hd.not_ge (hz ▸ card_le_degree_of_subset_roots hs)

lemma simultaneous_frame (ha : SHNF A) (hb : SHNF B) (h : r ≤ s) :
    ∃ t : Fin (samples k r), Charted A (sweep k r (t.val+1)) ∧
      Independent B (sweep k r (t.val+1)) := by
  obtain ⟨a,ha,_⟩ := ha.2
  obtain ⟨b,hb,_⟩ := hb.2
  let e : Fin r → Fin s := Fin.castLE h
  have he : Function.Injective e := by intro i j hh;exact Fin.ext (congrArg (fun i : Fin s => i.val) hh)
  let P := cert A a id * cert B b e
  have hp : P ≠ 0 := mul_ne_zero (cert_ne ha Function.injective_id) (cert_ne hb he)
  have hd : P.natDegree < samples k r := by
    unfold P
    apply lt_of_le_of_lt (natDegree_mul_le)
    have := cert_degree ha Function.injective_id
    have := cert_degree hb he
    unfold samples
    omega
  obtain ⟨t,ht⟩ := choose_regular P hp hd
  unfold P at ht
  rw [eval_mul] at ht
  have hn : (↑(t.val+1):ℤ) ≠ 0 := by positivity
  refine ⟨t,?_,det_independent (e:=e) ?_⟩
  · rw [Charted,cert_identity ha]
    exact mul_ne_zero (pow_ne_zero _ hn) (left_ne_zero_of_mul ht)
  · rw [cert_identity hb]
    exact mul_ne_zero (pow_ne_zero _ hn) (right_ne_zero_of_mul ht)

lemma full_hit (ha : SHNF A) (h : k ≤ r) (x : Vec (Fin k)) : Hit A x ↔ x = 0 := by
  obtain ⟨a,ha,_⟩ := ha.2
  have he : univ.image a = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injective _ ha.1.injective,card_univ,Fintype.card_fin,Fintype.card_fin]
    have hm := Fintype.card_le_of_injective a ha.1.injective
    rw [Fintype.card_fin,Fintype.card_fin] at hm
    omega
  refine ⟨fun hx => ?_,fun hz => by rw [hz];exact hit_zero _⟩
  by_contra hne
  obtain ⟨j,_,hj⟩ := nonpivot ha hx hne
  exact hj (he.symm ▸ mem_univ j)

def samplePoly (k : ℕ) (r : ℕ) (t : Fin (samples k r)) :=
  product (Classical.choice (schedule (Axis (k:=k) r))) (sweep k r (t.val+1))

def tests (k : ℕ) (j : Index k) := samplePoly k j.1.val j.2

theorem ordered_unique (ha : SHNF A) (hb : SHNF B) (h : r ≤ s)
    (he : ∀ i : Index k, matrixMeasure (tests k i) A = matrixMeasure (tests k i) B) :
    r = s ∧ HEq A B := by
  by_cases hr : r < k
  · obtain ⟨t,h₁,h₂⟩ := simultaneous_frame ha hb h
    exact chart_unique _ ha hb h₁ h₂ (he ⟨⟨r,hr⟩,t⟩)
  apply ha.unique hb
  intro x
  exact (full_hit ha (by omega) x).trans (full_hit hb (by omega) x).symm

theorem finite_family (k : ℕ) :
    ∃ F : Index k → MvPolynomial (Fin k) ℤ,
      (∀ i, Full (F i) ∧ ∀ x : Fin k → ℂ, (∀ j, ‖x j‖ = 1) → atTorus (F i) x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Mat (Fin r) k) (B : Mat (Fin s) k),
        SHNF A → SHNF B →
        (∀ i, matrixMeasure (F i) A = matrixMeasure (F i) B) → r = s ∧ HEq A B := by
  refine ⟨tests k,fun i => ⟨product_full _ _,product_ne _ _⟩,fun r s A B ha hb h => ?_⟩
  rcases le_total r s with he|he
  · exact ordered_unique ha hb he h
  · obtain ⟨hh,hh'⟩ := ordered_unique hb ha he (fun i => (h i).symm)
    exact ⟨hh.symm,hh'.symm⟩

end Smyth.Spec.Chart
