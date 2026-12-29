import Smyth.Local.Saturated

/-!
# Uniqueness of a full row rank saturated Hermite form

The first nonzero coordinate of any nonzero lattice vector occurs at
a pivot, and the pivot entry divides it. This recovers the pivots and
their heights. Applying the same test to a row difference then recovers
all the reduced entries at once.
-/
noncomputable section
namespace Smyth.Many
namespace SHNF

variable {r s k : ℕ} {A : Columns (Fin r) (Fin k)} {B : Columns (Fin s) (Fin k)}
  {a : Fin r → Fin k} {b : Fin s → Fin k}

theorem first (ha : Pivot A a) {w : Fin k → ℤ} (hw : ∃ c, combineRows A c = w)
    {l : Fin k} (hn : w l ≠ 0) (hz : ∀ j, j < l → w j = 0) :
    ∃ i, a i = l ∧ A l i ∣ w l := by
  classical
  obtain ⟨c,rfl⟩ := hw
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : S.Nonempty := by
    by_contra he
    exact hn (Finset.sum_eq_zero fun i hi => by
      rw [show c i = 0 from Classical.byContradiction
        (fun h => he ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩),zero_mul])
  obtain ⟨i,hi,hm⟩ := S.exists_min_image id hs
  have hc := (Finset.mem_filter.mp hi).2
  have e (j : Fin k) (hj : j ≤ a i) : combineRows A c j = c i * A j i := by
    apply Finset.sum_eq_single i
    · intro u hu he
      by_cases h : c u = 0
      · rw [h,zero_mul]
      have hle : i ≤ u := hm u (Finset.mem_filter.mpr ⟨hu,h⟩)
      rw [(ha.2 u).2 j (hj.trans_lt (ha.1 (lt_of_le_of_ne hle (Ne.symm he)))),mul_zero]
    · simp
  have ei : a i = l := by
    rcases lt_trichotomy (a i) l with h|h|h
    · exact (mul_ne_zero hc (ha.2 i).1.ne' ((e _ le_rfl).symm.trans (hz _ h))).elim
    · exact h
    · exact (hn ((e _ h.le).trans (by rw [(ha.2 i).2 l h,mul_zero]))).elim
  exact ⟨i,ei,by rw [e l ei.ge];exact dvd_mul_left _ _⟩

theorem alignment (ha : Pivot A a) (hb : Pivot B b) (hs : SHNF B)
    (hk : ∀ x, act B x = 0 → act A x = 0) (i : Fin r) :
    ∃ j, b j = a i ∧ B (a i) j ∣ A (a i) i :=
  first hb (rows hs hk i) (ha.2 i).1.ne' (ha.2 i).2

theorem height (ha : Pivot A a) (hb : Pivot B b) (hs : SHNF A) (ht : SHNF B)
    (hk : ∀ x, act A x = 0 ↔ act B x = 0) {i : Fin r} {j : Fin s} (he : a i = b j) :
    A (a i) i = B (b j) j := by
  obtain ⟨i',hi,di⟩ := alignment hb ha hs (fun x => (hk x).mp) j
  obtain ⟨j',hj,dj⟩ := alignment ha hb ht (fun x => (hk x).mpr) i
  have hu := ha.1.injective (hi.trans he.symm)
  have hv := hb.1.injective (hj.trans he)
  subst i' j'
  rw [← he] at di ⊢
  have h := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr di) (Int.natAbs_dvd_natAbs.mpr dj)
  have h1 := (ha.2 i).1
  have h2 := (hb.2 j).1
  rw [← he] at h2
  omega

lemma difference {w v : Fin k → ℤ} (ha : ∃ c, combineRows A c = w)
    (hb : ∃ c, combineRows A c = v) : ∃ c, combineRows A c = w - v := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  refine ⟨x-y,?_⟩
  funext i
  simp only [combineRows,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem equal_row (ha : Pivot A a) (hb : Pivot B b)
    (hra : ∀ i j, i < j → 0 ≤ A (a j) i ∧ A (a j) i < A (a j) j)
    (hrb : ∀ i j, i < j → 0 ≤ B (b j) i ∧ B (b j) i < B (b j) j)
    (hs : SHNF A) (ht : SHNF B) (hk : ∀ x, act A x = 0 ↔ act B x = 0)
    {i : Fin r} {j : Fin s} (he : a i = b j) :
    row A i = row B j := by
  classical
  by_contra hn
  let w := row A i - row B j
  have hm : ∃ c, combineRows A c = w :=
    difference (rows hs (fun _ h => h) i) (rows hs (fun x => (hk x).mp) j)
  let S := Finset.univ.filter (fun l => w l ≠ 0)
  have hne : S.Nonempty := by
    by_contra he'
    apply hn
    funext l
    exact sub_eq_zero.mp (Classical.byContradiction
      (fun h => he' ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ l,h⟩⟩) : w l = 0)
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image id hne
  have hnz := (Finset.mem_filter.mp hl).2
  have hz (t) (htl : t < l) : w t = 0 := by
    by_contra h
    exact htl.not_ge (hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ t,h⟩))
  obtain ⟨u,hu,hdiv⟩ := first ha hm hnz hz
  have lt : a i < l := by
    rcases lt_trichotomy (a i) l with h|h|h
    · exact h
    · have e := height ha hb hs ht hk he
      rw [← he,h] at e
      exact (hnz (sub_eq_zero.mpr e)).elim
    · exact (hnz (sub_eq_zero.mpr (((ha.2 i).2 l h).trans
        ((hb.2 j).2 l (h.trans_eq he)).symm))).elim
  obtain ⟨v,hv,_⟩ := alignment ha hb ht (fun x => (hk x).mpr) u
  have h1 := hra i u (ha.1.lt_iff_lt.mp (lt.trans_eq hu.symm))
  have h2 := hrb j v (hb.1.lt_iff_lt.mp (he.symm.trans_lt (lt.trans_eq (hv.trans hu).symm)))
  have hh := height ha hb hs ht hk hv.symm
  rw [hv,hu] at h2 hh
  rw [hu] at h1
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (Int.natAbs_dvd_natAbs.mpr hdiv)
  change (A l u).natAbs ≤ (A l i - B l j).natAbs at le
  omega

theorem match_rows (hs : SHNF A) (ht : SHNF B) (hk : ∀ x, act A x = 0 ↔ act B x = 0) :
    ∃ f : Fin r → Fin s, StrictMono f ∧ ∀ i, row A i = row B (f i) := by
  obtain ⟨a,ha,hra⟩ := hs.2
  obtain ⟨b,hb,hrb⟩ := ht.2
  choose f hf _ using alignment ha hb ht (fun x => (hk x).mpr)
  refine ⟨f,fun i j h => hb.1.lt_iff_lt.mp ?_,fun i =>
    equal_row ha hb hra hrb hs ht hk (hf i).symm⟩
  rw [hf,hf]
  exact ha.1 h

theorem unique (hs : SHNF A) (ht : SHNF B)
    (hk : ∀ x : Fin k → ℤ, (∑ i, x i • A i) = 0 ↔ (∑ i, x i • B i) = 0) :
    r = s ∧ HEq A B := by
  obtain ⟨f,hf,hrow⟩ := match_rows hs ht hk
  obtain ⟨g,hg,_⟩ := match_rows ht hs (fun x => (hk x).symm)
  have h1 : r ≤ s := by simpa using Fintype.card_le_of_injective _ hf.injective
  have h2 : s ≤ r := by simpa using Fintype.card_le_of_injective _ hg.injective
  have e := le_antisymm h1 h2
  subst s
  rw [hf.eq_id] at hrow
  refine ⟨rfl,heq_of_eq ?_⟩
  funext j i
  exact congrFun (hrow i) j

end SHNF
end Smyth.Many
