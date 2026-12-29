import Smyth.Saturation

/-!
# The saturated row lattice determined by the integer kernel

We use the definition preceding Theorem 4 of Smyth. Rows are independent
because there is a strictly increasing pivot in every row. In particular
the zero-row case is the empty matrix. No bound on the entries is needed.
-/
noncomputable section
namespace Smyth.Many

variable {k r s : ℕ}

/-- Saturation in the original real-span formulation. -/
def SaturatedRows (A : Columns (Fin r) (Fin k)) : Prop :=
  ∀ (w : Fin k → ℤ) (t : Fin r → ℝ),
    (∀ j, (w j:ℝ) = ∑ i, t i * (A j i:ℝ)) → ∃ c, combineRows A c = w

/-- Row Hermite form with no zero rows and with saturated row lattice. -/
def SHNF (A : Columns (Fin r) (Fin k)) : Prop :=
  SaturatedRows A ∧ ∃ a, Pivot A a ∧
    ∀ i j, i < j → 0 ≤ A (a j) i ∧ A (a j) i < A (a j) j

namespace SHNF

def act (A : Columns (Fin r) (Fin k)) : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun x := ∑ i, x i • A i
  map_add' := by intro x y;simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by intro m x;simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,
    smul_eq_mul,mul_smul]

lemma act_single (A : Columns (Fin r) (Fin k)) (i : Fin k) :
    act A (Pi.single i 1) = A i := by
  change (∑ j : Fin k, (Pi.single i 1 : Fin k → ℤ) j • A j) = A i
  simp [Pi.single_apply,ite_smul]

variable {A : Columns (Fin r) (Fin k)} {B : Columns (Fin s) (Fin k)}
  {a : Fin r → Fin k}

/-- Back substitution, retaining a nonzero integral denominator. -/
theorem scaled (ha : Pivot A a) (n : ℕ) (y : Fin r → ℤ)
    (hy : ∀ j : Fin r, n ≤ j.val → y j = 0) :
    ∃ (d : ℤ) (x : Fin k → ℤ), d ≠ 0 ∧ act A x = d • y := by
  induction n generalizing y with
  | zero =>
    have e : y = 0 := funext fun j => hy j (Nat.zero_le _)
    exact ⟨1,0,one_ne_zero,by rw [e,map_zero,smul_zero]⟩
  | succ n ih =>
    by_cases hn : n < r
    · let i : Fin r := ⟨n,hn⟩
      let c := A (a i) i
      have hc : c ≠ 0 := (ha.2 i).1.ne'
      let w := c • y - y i • A (a i)
      have hw (j : Fin r) (hj : n ≤ j.val) : w j = 0 := by
        rcases eq_or_lt_of_le hj with e|e
        · have h : i = j := Fin.ext e
          subst j
          simp [w,c,mul_comm]
        · have lt : i < j := e
          simp [w,hy j e,(ha.2 j).2 _ (ha.1 lt)]
      obtain ⟨d,x,hd,hx⟩ := ih w hw
      refine ⟨d*c,x + d • (y i • Pi.single (a i) 1),mul_ne_zero hd hc,?_⟩
      rw [map_add,hx,map_smul,map_smul,act_single,← smul_add]
      unfold w
      rw [sub_add_cancel,mul_smul]
    · exact ih y (fun j hj => (hn (lt_of_le_of_lt hj j.isLt)).elim)

/-- Simultaneous integral lifts of a common multiple of the coordinate rows. -/
theorem lifts (ha : Pivot A a) :
    ∃ (D : ℤ) (z : Fin r → Fin k → ℤ), D ≠ 0 ∧
      ∀ i, act A (z i) = D • Pi.single i 1 := by
  classical
  choose d x hd hx using fun i : Fin r =>
    scaled ha r (Pi.single i 1) (fun j h => (not_le_of_gt j.isLt h).elim)
  refine ⟨∏ i, d i,fun i => (∏ j ∈ Finset.univ.erase i, d j) • x i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),?_⟩
  intro i
  rw [map_smul,hx,← mul_smul,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem rows (ha : SHNF A) (hk : ∀ x, act A x = 0 → act B x = 0) (j : Fin s) :
    ∃ c, combineRows A c = row B j := by
  obtain ⟨hs,a,hp,_⟩ := ha
  obtain ⟨D,z,hd,hz⟩ := lifts hp
  apply hs _ (fun i => (act B (z i) j : ℝ) / D)
  intro l
  have e : act A (D • Pi.single l 1 - ∑ i, A l i • z i) = 0 := by
    rw [map_sub,map_smul,act_single,map_sum,sub_eq_zero]
    funext u
    simp only [Finset.sum_apply,map_smul,hz,Pi.smul_apply,Pi.single_apply,
      smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp [mul_comm]
  have eb := hk _ e
  rw [map_sub,map_smul,act_single,map_sum,sub_eq_zero] at eb
  have ev := congrFun eb j
  simp only [Pi.smul_apply,Finset.sum_apply,map_smul,smul_eq_mul] at ev
  have he : (D:ℝ)*B l j = ∑ i, (A l i:ℝ) * act B (z i) j := by exact_mod_cast ev
  have hd' : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  apply mul_left_cancel₀ hd'
  rw [row,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

end SHNF
end Smyth.Many
