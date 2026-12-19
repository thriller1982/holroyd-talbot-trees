module

public import HTTrees.IntervalFaces
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace HTTrees

def TwoIntersecting (P : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, 2 ≤ (A ∩ B).card

def IsPivotal (P : Finset (Finset ℕ)) (v : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ Finset.range v ∧ insert v D ∈ P ∧ D ∉ P

private theorem pivotal_last_not_mem {v : ℕ} {D : Finset ℕ} (h : D ⊆ Finset.range v) :
    v ∉ D := fun hv => (Nat.lt_irrefl v) (Finset.mem_range.mp (h hv))

theorem pivotal_inter_nonempty {P : Finset (Finset ℕ)} (hP : TwoIntersecting P)
    {v : ℕ} {D E : Finset ℕ} (hD : IsPivotal P v D) (hE : IsPivotal P v E) :
    1 ≤ (D∩E).card := by
  have H := hP _ hD.2.1 _ hE.2.1
  rw [show insert v D ∩ insert v E = insert v (D∩E) by ext y; simp; tauto,
    Finset.card_insert_of_notMem (pivotal_last_not_mem (Finset.inter_subset_left.trans hD.1))] at H
  omega

theorem absent_meets_pivotal {P : Finset (Finset ℕ)} (hP : TwoIntersecting P)
    {v : ℕ} {D E : Finset ℕ} (hD : D ∈ P) (hv : v ∉ D)
    (hE : IsPivotal P v E) : 2 ≤ (D∩E).card := by
  have H := hP _ hD _ hE.2.1
  rwa [show D ∩ insert v E = D∩E by ext y; by_cases h : y=v <;> simp [h,hv]] at H

/-- Conflicts within the pivotal section only occur on complementary ranks;
indeed a conflicting pair must cover every remaining position. -/
theorem pivotal_conflict_union {P : Finset (Finset ℕ)} (hs : ShiftedFaces P)
    (hP : TwoIntersecting P) {v : ℕ} {D E : Finset ℕ}
    (hD : IsPivotal P v D) (hE : IsPivotal P v E) (hbad : (D∩E).card < 2) :
    D ∪ E = Finset.range v := by
  apply Finset.Subset.antisymm (Finset.union_subset hD.1 hE.1)
  intro x hx
  by_contra hn
  have hnxD : x ∉ D := fun h => hn (Finset.mem_union.mpr (Or.inl h))
  have hnxE : x ∉ E := fun h => hn (Finset.mem_union.mpr (Or.inr h))
  have hxv := Finset.mem_range.mp hx
  have hA := hs _ hD.2.1 hxv (Finset.mem_insert_self _ _) (by
    simp [Nat.ne_of_lt hxv,hnxD])
  rw [Finset.erase_insert (pivotal_last_not_mem hD.1)] at hA
  have H := hP _ hA _ hE.2.1
  have HI : insert x D ∩ insert v E = D∩E := by
    ext y
    by_cases h : y=x
    · subst y
      simp [hnxD,hnxE,Nat.ne_of_lt hxv]
    · by_cases hv : y=v
      · subst y
        simp [h,pivotal_last_not_mem hD.1]
      · simp [h,hv]
  rw [HI] at H
  omega

theorem pivotal_conflict_ranks {P : Finset (Finset ℕ)} (hs : ShiftedFaces P)
    (hP : TwoIntersecting P) {v : ℕ} {D E : Finset ℕ}
    (hD : IsPivotal P v D) (hE : IsPivotal P v E) (hbad : (D∩E).card < 2) :
    D.card+E.card = v+1 := by
  have H := Finset.card_union_add_card_inter D E
  rw [pivotal_conflict_union hs hP hD hE hbad,Finset.card_range] at H
  have HI := pivotal_inter_nonempty hP hD hE
  omega

theorem pivotal_missing_same_meet {P : Finset (Finset ℕ)} (hs : ShiftedFaces P)
    (hP : TwoIntersecting P) {v x : ℕ} {D E : Finset ℕ}
    (hD : IsPivotal P v D) (hE : IsPivotal P v E)
    (hx : x < v) (hDx : x ∉ D) (hEx : x ∉ E) :
    2 ≤ (D∩E).card := by
  by_contra! h
  have U := pivotal_conflict_union hs hP hD hE h
  have H : x ∈ D ∪ E := U ▸ Finset.mem_range.mpr hx
  simpa [hDx,hEx] using H

/-- Averaging over missed points, for arbitrary real/rational prefix masses. -/
theorem missing_point_weight_average {A : Type*} [DecidableEq A] (T : Finset A)
    (hn : T.Nonempty) (F : Finset (Finset A)) (j : ℕ) (w : Finset A → ℚ)
    (h : ∀ S ∈ F, (T \ S).card=j) :
    ∃ x ∈ T, (j : ℚ)*(∑ S ∈ F,w S) ≤
      (T.card : ℚ)*∑ S ∈ F.filter (fun S => x ∉ S),w S := by
  let W (x : A) := ∑ S ∈ F.filter (fun S => x ∉ S),w S
  have HE : (∑ x ∈ T,W x) = (j : ℚ)*(∑ S ∈ F,w S) := by
    simp only [W,Finset.sum_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [← Finset.sum_filter,← Finset.sdiff_eq_filter,Finset.sum_const,h S hS,nsmul_eq_mul]
  obtain ⟨x,hx,H⟩ := Finset.exists_max_image T W hn
  refine ⟨x,hx,?_⟩
  rw [← HE]
  calc
    _ ≤ ∑ _y ∈ T,W x := Finset.sum_le_sum H
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem pivotal_disjoint_rank_mass {a b p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p*a+(1-p)*b ≤ max a b := by
  calc
    _ ≤ p*(max a b)+(1-p)*(max a b) := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr h1))
    _ = _ := by ring

#print axioms pivotal_conflict_ranks
#print axioms missing_point_weight_average

end HTTrees
