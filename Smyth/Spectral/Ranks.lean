import Smyth.Spectral.Result
/-!
The four extreme ranks in every number of variables. A nonzero integer
relation has a nonzero coordinate outside the pivot columns, by considering
its last nonzero entry.
-/
noncomputable section
open Finset Smyth.Many
namespace Smyth.Spec

variable {r s k : ℕ} {A : Columns (Fin r) (Fin k)} {B : Columns (Fin s) (Fin k)}
  {a : Fin r → Fin k}

lemma nonpivot (ha : Pivot A a) {x : Vec (Fin k)} (hx : Hit A x) (hne : x ≠ 0) :
    ∃ j, x j ≠ 0 ∧ j ∉ univ.image a := by
  let S := univ.filter (fun j => x j ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := some_coord hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image id hs
  have h : x j ≠ 0 := (mem_filter.mp hj).2
  refine ⟨j,h,fun hp => ?_⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  have he := congrFun hx i
  rw [imageVec_apply,Pi.zero_apply,sum_eq_single (a i)] at he
  · exact mul_ne_zero h (ha.2 i).1.ne' he
  · intro l _ hl
    by_cases hzero : x l = 0
    · simp [hzero]
    have hle : l ≤ a i := hmax l (mem_filter.mpr ⟨mem_univ _,hzero⟩)
    rw [(ha.2 i).2 l (lt_of_le_of_ne hle hl),mul_zero]
  · simp

lemma nonpivot_unique (ha : Pivot A a) (hr : k ≤ r + 1)
    {i j : Fin k} (hi : i ∉ univ.image a) (hj : j ∉ univ.image a) :
    i = j := by
  by_contra hne
  have hi' : i ∉ insert j (univ.image a) := by simp [hne,hi]
  have he := card_le_univ (insert i (insert j (univ.image a)))
  rw [card_insert_of_notMem hi',card_insert_of_notMem hj,card_image_of_injective _ ha.1.injective,
    card_univ,Fintype.card_fin,Fintype.card_fin] at he
  omega

lemma high (ha : SHNF A) (hr : k ≤ r + 1) : Thin A := by
  obtain ⟨a,ha,_⟩ := ha.2
  intro x y hx hy hne
  obtain ⟨i,hi,hp⟩ := nonpivot ha hx hne
  refine ⟨y i, x i, hi, sub_eq_zero.mp ?_⟩
  have ht : Hit A (y i • x - x i • y) := by
    apply hit_sub _ ((hit_smul hi).mpr hy)
    by_cases hz : y i = 0
    · rw [hz,zero_smul]; exact hit_zero A
    · exact (hit_smul hz).mpr hx
  by_contra h
  obtain ⟨j,hj,hq⟩ := nonpivot ha ht h
  have e := nonpivot_unique ha hr hp hq
  subst j
  apply hj
  change y i * x i - x i * y i = 0
  ring

lemma low_rank (A : Columns (Fin r) (Fin k)) (hr : r ≤ 1) : Low A := by
  intro i j u v
  have eq : u = v := Fin.ext (by omega)
  rw [eq]

def Edge (k r : ℕ) := r ≤ 1 ∨ k ≤ r+1

lemma edge (ha : SHNF A) (h : Edge k r) : Low A ∨ Thin A :=
  h.imp (low_rank A) (high ha)

theorem Data.edges (u : Data (Fin k)) (ha : SHNF A) (hb : SHNF B)
    (hr : Edge k r) (hs : Edge k s)
    (he : matrixMeasure u.P A = matrixMeasure u.P B) :
    r = s ∧ HEq A B :=
  ha.unique hb ((u.distinct (edge ha hr) (edge hb hs)).mp he)

theorem four_ranks (k : ℕ) :
    ∃ P : MvPolynomial (Fin k) ℤ, Full P ∧
      (∀ x : Fin k → ℂ, (∀ i, ‖x i‖ = 1) → atTorus P x ≠ 0) ∧
      ∀ (r s : ℕ) (A : Columns (Fin r) (Fin k)) (B : Columns (Fin s) (Fin k)),
        SHNF A → SHNF B → ((r ≤ 1 ∧ s ≤ 1) ∨ k ≤ r+1 ∨ k ≤ s+1) →
          matrixMeasure P A = matrixMeasure P B → r = s ∧ HEq A B := by
  obtain ⟨u⟩ := exists_data (Fin k)
  refine ⟨u.P,u.full,u.torus,fun r s A B ha hb hh he => ha.unique hb ?_⟩
  rcases hh with ⟨hr,hs⟩|hr|hs
  · exact u.low (low_rank A hr) (low_rank B hs) he
  · exact u.thin (high ha hr) he
  · exact fun x => (u.thin (high hb hs) he.symm x).symm

end Smyth.Spec
