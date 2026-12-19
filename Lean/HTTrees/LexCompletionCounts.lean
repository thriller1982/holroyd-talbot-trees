module

public import HTTrees.LexRankPrefixes
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace HTTrees

variable {α : Type*} [DecidableEq α]

def boundedUpperLayer (R : Finset α) (k : ℕ) (Y : Finset (Finset α)) : Finset (Finset α) :=
  (R.powersetCard k).filter (fun A => (Y.filter fun B => B ⊆ A).Nonempty)

theorem mem_boundedUpperLayer {R : Finset α} {k : ℕ} {Y : Finset (Finset α)} {A : Finset α} :
    A∈boundedUpperLayer R k Y ↔ A⊆R ∧ A.card=k ∧ ∃ B∈Y,B⊆A := by
  unfold boundedUpperLayer
  rw [Finset.mem_filter,Finset.mem_powersetCard]
  simp only [Finset.Nonempty,Finset.mem_filter,← and_assoc]

private theorem boundedUpperLayer_fiber {R T B : Finset α} (hT : T ⊆ B \ R)
    {k : ℕ} (hk : T.card≤k) {Y : Finset (Finset α)}
    (hY : ∀ A∈Y,A⊆R ∩ B) :
    (boundedUpperLayer B k Y).filter (fun A => A\R=T) =
      (boundedUpperLayer (R∩B) (k-T.card) Y).image (fun A => A∪T) := by
  ext A
  rw [Finset.mem_filter,mem_boundedUpperLayer,Finset.mem_image]
  constructor
  · rintro ⟨⟨hAB,hAk,D,hD,hDA⟩,hAR⟩
    refine ⟨A∩R,mem_boundedUpperLayer.mpr ⟨Finset.subset_inter Finset.inter_subset_right (Finset.inter_subset_left.trans hAB),?_,
      D,hD,Finset.subset_inter hDA ((hY D hD).trans Finset.inter_subset_left)⟩,?_⟩
    · have H := Finset.card_sdiff_add_card_inter (s:=A) (t:=R)
      rw [hAR,hAk] at H
      omega
    · rw [← hAR]
      ext x
      by_cases h : x∈R <;> simp [h]
  · rintro ⟨S,hS,rfl⟩
    obtain ⟨hSR,hSk,D,hD,hDS⟩ := mem_boundedUpperLayer.mp hS
    have hc : Disjoint S T := Finset.disjoint_left.mpr (fun x hx hy =>
      (Finset.mem_sdiff.mp (hT hy)).2 (Finset.inter_subset_left (hSR hx)))
    refine ⟨⟨Finset.union_subset (hSR.trans Finset.inter_subset_right)
      (hT.trans Finset.sdiff_subset),by rw [Finset.card_union_of_disjoint hc,hSk,Nat.sub_add_cancel hk],
      D,hD,hDS.trans Finset.subset_union_left⟩,?_⟩
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨hx | hx,hn⟩
      · exact False.elim (hn (Finset.inter_subset_left (hSR hx)))
      · exact hx
    · intro hx
      exact ⟨Or.inr hx,(Finset.mem_sdiff.mp (hT hx)).2⟩

private theorem boundedUpperLayer_fiber_card {R T B : Finset α} (hT : T ⊆ B \ R)
    {k : ℕ} {Y : Finset (Finset α)} (hY : ∀ A∈Y,A⊆R ∩ B) :
    ((boundedUpperLayer B k Y).filter (fun A => A\R=T)).card =
      if T.card≤k then (boundedUpperLayer (R∩B) (k-T.card) Y).card else 0 := by
  by_cases hk : T.card≤k
  · rw [ite_eq_left hk,boundedUpperLayer_fiber hT hk hY]
    apply Finset.card_image_of_injOn
    intro S hS U hU h
    have hSR := (mem_boundedUpperLayer.mp hS).1.trans Finset.inter_subset_left
    have hUR := (mem_boundedUpperLayer.mp hU).1.trans Finset.inter_subset_left
    have H (A : Finset α) (hA : A⊆R) : (A∪T)∩R=A := by
      ext x
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hx | hx,hr⟩
        · exact hx
        · exact False.elim ((Finset.mem_sdiff.mp (hT hx)).2 hr)
      · exact fun hx => ⟨Or.inl hx,hA hx⟩
    change S ∪ T = U ∪ T at h
    rw [← H S hSR,← H U hUR,h]
  · rw [ite_eq_right hk]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hA,hAR⟩ := Finset.mem_filter.mp hA
    have H := Finset.card_le_card (Finset.sdiff_subset : A\R⊆A)
    rw [hAR,(mem_boundedUpperLayer.mp hA).2.1] at H
    exact hk H

/-- Count completions by the subset chosen in the upper block. -/
theorem boundedUpperLayer_card_split (B R : Finset α) (k : ℕ) (Y : Finset (Finset α))
    (hY : ∀ A∈Y,A⊆R∩B) :
    (boundedUpperLayer B k Y).card =
      ∑ T ∈ (B\R).powerset, if T.card≤k then (boundedUpperLayer (R∩B) (k-T.card) Y).card else 0 := by
  have H (A : Finset α) (hA : A ∈ boundedUpperLayer B k Y) : A\R ∈ (B\R).powerset :=
    Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left _ (mem_boundedUpperLayer.mp hA).1)
  have he := Finset.sum_fiberwise_of_maps_to (g:=fun A => A\R) (M:=ℕ) H (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at he
  rw [← he]
  exact Finset.sum_congr rfl (fun T hT => boundedUpperLayer_fiber_card (Finset.mem_powerset.mp hT) hY)

/-- Pointwise minimization of the lower block shadows minimizes the whole completion family. -/
theorem boundedUpperLayer_card_le_of_split (B R : Finset α) (k : ℕ) {Y Z : Finset (Finset α)}
    (hY : ∀ A∈Y,A⊆R∩B) (hZ : ∀ A∈Z,A⊆R∩B)
    (h : ∀ j ≤ k, (boundedUpperLayer (R∩B) j Y).card ≤ (boundedUpperLayer (R∩B) j Z).card) :
    (boundedUpperLayer B k Y).card ≤ (boundedUpperLayer B k Z).card := by
  rw [boundedUpperLayer_card_split _ _ _ _ hY,boundedUpperLayer_card_split _ _ _ _ hZ]
  exact Finset.sum_le_sum (fun T _ => by split; exact h _ (Nat.sub_le ..); rfl)

#print axioms boundedUpperLayer_card_split

end HTTrees
