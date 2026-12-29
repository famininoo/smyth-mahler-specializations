import Smyth.Spectral.Base

/-! Multinomial expansion by counting words, grouped into signed exponent vectors. -/
noncomputable section
open Finset Smyth.Many
open scoped Classical
namespace Smyth.Spec

variable {ι κ : Type} [Fintype ι] {d : ℕ}

def count (f : Fin d → ι) (i : ι) := (univ.filter (fun a => f a = i)).card

def signed (σ : ι → Bool) (f : Fin d → ι) : Vec ι :=
  fun i => step (σ i) * count f i

omit [Fintype ι] in
lemma signed_abs (σ : ι → Bool) (f : Fin d → ι) (i : ι) :
    (signed σ f i).natAbs = count f i := by
  cases h : σ i <;> simp [signed,step,h]

lemma signed_len (σ : ι → Bool) (f : Fin d → ι) : len (signed σ f) = d := by
  unfold len
  simp_rw [signed_abs,count]
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
    (sum_fiberwise univ f (fun _ => (1:ℕ)))

lemma signed_code (p : Labels ι) (σ : ι → Bool) (f : Fin d → ι) :
    code p (signed σ f) = ∏ j, prime p (f j) (σ (f j)) := by
  unfold code
  rw [←prod_fiberwise univ f (fun j => prime p (f j) (σ (f j)))]
  apply prod_congr rfl
  intro i _
  rw [signed_abs]
  have he : prime p i (negBit (signed σ f i)) ^ count f i = prime p i (σ i) ^ count f i := by
    by_cases hc : count f i = 0
    · simp [hc]
    · have hne : negBit (signed σ f i) = σ i := by
        cases h : σ i <;> simp [negBit,signed,step,h]
        omega
      rw [hne]
  rw [he]
  unfold count
  rw [←prod_const]
  apply prod_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

lemma signed_map (A : Columns κ ι) (σ : ι → Bool) (f : Fin d → ι) :
    imageVec A (signed σ f) = ∑ j, step (σ (f j)) • A (f j) := by
  unfold imageVec
  rw [←sum_fiberwise univ f (fun j => step (σ (f j)) • A (f j))]
  apply sum_congr rfl
  intro i _
  have he : signed σ f i • A i = count f i • (step (σ i) • A i) := by
    rw [signed,mul_comm,mul_smul,natCast_zsmul]
  rw [he]
  unfold count
  rw [←sum_const]
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

lemma words_surject (v : Vec ι) : ∃ σ : ι → Bool, ∃ f : Fin (len v) → ι, signed σ f = v := by
  have h : Fintype.card (Fin (len v)) = Fintype.card (Σ i, Fin (v i).natAbs) := by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simp only [len,Fintype.card_fin]
  let e := Fintype.equivOfCardEq h
  let f (j) := (e j).1
  refine ⟨fun i => negBit (v i),f,?_⟩
  funext i
  have hc : count f i = (v i).natAbs := by
    unfold count
    calc
      _ = ∑ j, if f j = i then (1:ℕ) else 0 := by simp
      _ = ∑ a : (Σ i, Fin (v i).natAbs), if a.1 = i then (1:ℕ) else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        rw [sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
  rw [signed,hc]
  simp only [step,negBit,decide_eq_true_eq]
  split_ifs <;> omega

def mult (v : Vec ι) : ℕ :=
  (univ.filter (fun a : (ι → Bool) × (Fin (len v) → ι) => signed a.1 a.2 = v)).card

lemma mult_pos (v : Vec ι) : 0 < mult v := by
  obtain ⟨σ,f,h⟩ := words_surject v
  exact card_pos.mpr ⟨(σ,f),mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma mult_eq (v : Vec ι) (h : len v = d) :
    mult v = (univ.filter (fun a : (ι → Bool) × (Fin d → ι) => signed a.1 a.2 = v)).card := by
  subst d
  rfl

lemma mult_bound (v : Vec ι) :
    mult v ≤ 2^(Fintype.card ι) * (Fintype.card ι) ^ len v := by
  unfold mult
  refine le_trans (card_filter_le _ _) ?_
  simp

end Smyth.Spec
