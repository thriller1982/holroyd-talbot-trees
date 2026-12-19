module

public import HTTrees.CappedPrefixProjection
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace HTTrees

theorem cappedProjection_eq_self {A : Finset ℕ} {k b : ℕ}
    (hA : A.card = k) (hBox : A ⊆ Finset.range (k+b)) :
    cappedProjection A k b = A := by
  have H : prefixCount A (k+b) = k := by
    rw [prefixCount,Finset.inter_eq_left.mpr hBox,hA]
  rw [cappedProjection_cutoff le_rfl (show k+b-prefixCount A (k+b)=b by rw [H]; omega),
    Finset.inter_eq_left.mpr hBox,Finset.sdiff_self,Finset.union_empty]

/-- For a shifted uniform family the projection has exactly the
same image as restriction to the capped ground interval. -/
theorem cappedProjection_image_eq_restriction {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {k : ℕ} (hRank : ∀ A ∈ P, A.card=k) (b : ℕ) :
    P.image (fun A => cappedProjection A k b) = P.filter (fun A => A ⊆ Finset.range (k+b)) := by
  classical
  ext A
  rw [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact ⟨mem_of_prefixDominates hP hB ((cappedProjection_card (hRank B hB) b).trans (hRank B hB).symm)
      (cappedProjection_dominates (hRank B hB) b),cappedProjection_subset B k b⟩
  · rintro ⟨hA,hBox⟩
    exact ⟨A,hA,cappedProjection_eq_self (hRank A hA) hBox⟩

/-- Two cross-intersecting complementary ranks in a common finite
interval occupy at most a full layer after complementation. -/
theorem cross_rank_card_sum_le {P Q : Finset (Finset ℕ)} {k b : ℕ}
    (hP : ∀ A ∈ P, A.card=k ∧ A ⊆ Finset.range (k+b))
    (hQ : ∀ B ∈ Q, B.card=b ∧ B ⊆ Finset.range (k+b))
    (hCross : ∀ A ∈ P, ∀ B ∈ Q, ¬ Disjoint A B) :
    P.card+Q.card ≤ (k+b).choose k := by
  classical
  let R := Finset.range (k+b)
  let c (B : Finset ℕ) := R \ B
  have hd : Disjoint P (Q.image c) := by
    refine Finset.disjoint_left.mpr ?_
    intro A hA H
    obtain ⟨B,hB,e⟩ := Finset.mem_image.mp H
    exact hCross A hA B hB (e ▸ Finset.disjoint_sdiff.symm)
  have hc : (Q.image c).card = Q.card := by
    apply Finset.card_image_of_injOn
    intro B hB C hC he
    have H := congrArg c he
    change R \ (R \ B) = R \ (R \ C) at H
    rwa [Finset.sdiff_sdiff_eq_self (hQ B hB).2,Finset.sdiff_sdiff_eq_self (hQ C hC).2] at H
  have hin : P ∪ Q.image c ⊆ R.powersetCard k := by
    intro A hA
    apply Finset.mem_powersetCard.mpr
    rcases Finset.mem_union.mp hA with hA | hA
    · exact ⟨(hP A hA).2,(hP A hA).1⟩
    · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
      refine ⟨Finset.sdiff_subset,?_⟩
      change (R \ B).card=k
      rw [Finset.card_sdiff_of_subset (hQ B hB).2,(hQ B hB).1]
      simp
  have H := Finset.card_le_card hin
  rw [Finset.card_union_of_disjoint hd,hc,Finset.card_powersetCard] at H
  simpa [R] using H

#print axioms cappedProjection_image_eq_restriction
#print axioms cross_rank_card_sum_le

end HTTrees
