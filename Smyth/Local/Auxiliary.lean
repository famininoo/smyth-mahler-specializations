import Smyth.Local.Specialize

/-!
# Separating all one-row substitutions in the presence of an extra factor

The same auxiliary factor works for every pair of rows. Its scale c is free
to be as large as the Fourier estimates require.
-/
noncomputable section
namespace Smyth.Many

variable {ι : Type} {u v : ι → ℤ}

lemma EqualTests.neg_left (h : EqualTests u v) : EqualTests (-u) v := by
  intro i j b
  rw [← h i j b]
  cases b <;> simp only [Pi.neg_apply,share,if_true,Bool.false_eq_true,if_false,weight_neg]

lemma EqualTests.neg_right (h : EqualTests u v) : EqualTests u (-v) :=
  fun i j b => (EqualTests.neg_left (u:=v) (v:=u) (fun a b c => (h a b c).symm) i j b).symm

lemma EqualTests.proportional (h : EqualTests u v) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ i, a * u i = b * v i := by
  by_cases hu : ∀ i, u i = 0
  · exact ⟨1,1,one_ne_zero,one_ne_zero,fun i => by rw [hu i,(h.same_zero i).mp (hu i)]⟩
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  have hv := mt (h.same_zero i).mpr hi
  refine ⟨v i,u i,hv,hi,fun j => ?_⟩
  rcases lt_or_gt_of_ne hi with h₁|h₁ <;> rcases lt_or_gt_of_ne hv with h₂|h₂
  · simpa using (h.neg_left.neg_right.cross i (neg_pos.mpr h₁) (neg_pos.mpr h₂) j).symm
  · simpa using (h.neg_left.cross i (neg_pos.mpr h₁) h₂ j).symm
  · simpa using (h.neg_right.cross i h₁ (neg_pos.mpr h₂) j).symm
  · exact (h.cross i h₁ h₂ j).symm

variable [Fintype ι]

lemma large_markers (N : ℕ) :
    ∃ p : Test ι → Nat.Primes, Function.Injective p ∧ ∀ t, N < (p t).val := by
  let S : Set ℕ := {n | n.Prime ∧ N < n}
  have hS : S.Infinite := by
    intro hf
    obtain ⟨m,hm⟩ := hf.bddAbove
    obtain ⟨n,hn,he⟩ := Nat.exists_infinite_primes (N+m+1)
    have h := hm (show n ∈ S from ⟨he,by omega⟩)
    omega
  let : Infinite S := hS.to_subtype
  let f := (Fintype.equivFin (Test ι)).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding S))
  refine ⟨fun t => ⟨(f t).val,(f t).property.1⟩,?_,fun t => (f t).property.2⟩
  exact fun _ _ he => f.injective (Subtype.ext (congrArg (fun p : Nat.Primes => p.val) he))

theorem auxiliary_exists {C : ℕ} (hC : 3 ≤ C) {U : MvPolynomial ι ℤ}
    (hU : ∀ x : ι → ℂ, (∀ i, ‖x i‖ = 1) → atTorus U x ≠ 0) :
    ∃ p : Test ι → Nat.Primes, ∀ u v : ι → ℤ,
    rowMeasure (U * auxiliary C p) u = rowMeasure (U * auxiliary C p) v →
      ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ i, a * u i = b * v i := by
  obtain ⟨p,hp,hb⟩ := large_markers (ι:=ι) (Local.mass U)
  refine ⟨p,fun u v he => EqualTests.proportional ?_⟩
  have e := congrArg Real.exp he
  rw [Local.product_exp U u hU hC,Local.product_exp U v hU hC] at e
  intro i j b
  let t : Test ι := (i,j,b)
  let : Fact (p t).val.Prime := ⟨(p t).property⟩
  obtain ⟨m,hm⟩ := Local.marker hC p hp u t
  obtain ⟨n,hn⟩ := Local.marker hC p hp v t
  have h := Local.compare (Real.exp_pos _) (Real.exp_pos _)
    (Local.harmless U u hU (hb t)) (Local.harmless U v hU (hb t)) hm hn e
  exact (split_rate (weight_bounds _ _) (weight_bounds _ _) h).2

end Smyth.Many
