module

public import HTTrees.SpectralProjectionFamilies
public import HTTrees.IntervalPartition
public import HTTrees.ShiftPrefix

@[expose] public section

namespace HTTrees

open scoped BigOperators

theorem spectralTail_card (m j : ℕ) : (spectralTail m j).card=j := by
  simp [spectralTail]

theorem spectralTail_prefixCount (m j n : ℕ) :
    prefixCount (spectralTail m j) n = min j (n-m) := by
  have E : spectralTail m j ∩ Finset.range n=Finset.Ico m (min (m+j) n) := by
    ext x
    simp [spectralTail,Finset.mem_Ico,lt_min_iff,and_assoc]
  rw [prefixCount,E,Nat.card_Ico]
  omega

theorem disjoint_spectralTail_of_prefix {A : Finset ℕ} {m : ℕ} (hA : A⊆Finset.range m) (j : ℕ) :
    Disjoint (spectralTail m j) A := by
  apply Finset.disjoint_left.mpr
  intro x ht ha
  exact (not_lt_of_ge (Finset.mem_Ico.mp ht).1) (Finset.mem_range.mp (hA ha))

theorem replace_marker_by_spectral_tail {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {A B : Finset ℕ} {m : ℕ} (hA : A⊆Finset.range m)
    (hB : Disjoint B (Finset.range m)) (h : B∪A∈P) :
    A∪spectralTail m B.card∈P := by
  apply mem_of_prefixDominates hP h
  · rw [Finset.card_union_of_disjoint (disjoint_spectralTail_of_prefix hA _).symm,
      Finset.card_union_of_disjoint (hB.mono_right hA),spectralTail_card,Nat.add_comm]
  · intro n
    have H (T S : Finset ℕ) (h : Disjoint T S) :
        prefixCount (T∪S) n=prefixCount T n+prefixCount S n := by
      unfold prefixCount
      rw [Finset.union_inter_distrib_right,Finset.card_union_of_disjoint
        (h.mono Finset.inter_subset_left Finset.inter_subset_left)]
    rw [H B A (hB.mono_right hA),H A _ (disjoint_spectralTail_of_prefix hA _).symm,
      spectralTail_prefixCount]
    have h₁ : prefixCount B n ≤ B.card := Finset.card_le_card Finset.inter_subset_left
    have h₂ : prefixCount B n ≤ n-m := by
      have E : B ∩ Finset.range n ⊆ Finset.Ico m n := by
        intro x hx
        obtain ⟨hb,hr⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_Ico.mpr ⟨le_of_not_gt (fun hm=>Finset.disjoint_left.mp hB hb (Finset.mem_range.mpr hm)),
          Finset.mem_range.mp hr⟩
      simpa [prefixCount] using Finset.card_le_card E
    omega

/-- Inject each face in a fixed canonical interval into the corresponding
ordinary projected slice, after moving the marker to the first tail positions. -/
theorem markerInterval_member_card_le {P X : Finset (Finset ℕ)} {s q : ℕ}
    (hX : ShiftedFaces X) {B : Finset ℕ} (hB : B∈prefixMarkers P (2*s)) :
    ((markerInterval (2*s) B).filter (fun C=>C∈X ∧ C.card=q)).card  ≤ 
      if B.card ≤ q then (spectralProjection X q s B.card).card else 0 := by
  let m := 2*s-B.card
  have dis : Disjoint B (Finset.range m) := (Finset.mem_filter.mp hB).2.2.mono_right
    (Finset.range_subset_range.mpr (by omega))
  have splitC (C : Finset ℕ) (hC : C∈markerInterval (2*s) B) :
      ∃ A⊆Finset.range m, C=B∪A ∧ C\B=A ∧ C.card=B.card+A.card := by
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hC
    have S := Finset.mem_powerset.mp hA
    have D := dis.mono_right S
    refine ⟨A,S,rfl,?_,Finset.card_union_of_disjoint D⟩
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun ⟨h,hb⟩=>h.resolve_left hb,fun ha=>⟨Or.inr ha,fun hb=>Finset.disjoint_left.mp D hb ha⟩⟩
  by_cases hq : B.card ≤ q
  · rw [ite_eq_left hq]
    apply Finset.card_le_card_of_injOn (fun C=>C\B)
    · intro C hC
      obtain ⟨hCm,hCX,hCq⟩ := Finset.mem_filter.mp hC
      obtain ⟨A,hA,Eq,Es,Ec⟩ := splitC C hCm
      change C\B∈spectralProjection X q s B.card
      rw [Es,spectralProjection_mem]
      refine ⟨Finset.mem_powersetCard.mpr ⟨hA,by omega⟩,?_⟩
      exact replace_marker_by_spectral_tail hX hA dis (Eq ▸ hCX)
    · intro C hC D hD E
      obtain ⟨A,_,EC,EA,_⟩ := splitC C (Finset.mem_filter.mp hC).1
      obtain ⟨T,_,ED,ET,_⟩ := splitC D (Finset.mem_filter.mp hD).1
      change C\B=D\B at E
      rw [EA,ET] at E
      rw [EC,ED,E]
  · rw [ite_eq_right hq]
    have E : (markerInterval (2*s) B).filter (fun C=>C∈X ∧ C.card=q)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hc
      obtain ⟨hCm,_,eq⟩ := Finset.mem_filter.mp hc
      obtain ⟨A,_,_,_,E⟩ := splitC C hCm
      omega
    simp [E]

theorem spectral_marker_count_bound {P X : Finset (Finset ℕ)} {s q : ℕ} (hq : q ≤ 2*s)
    (hP₁ : DownwardFaces P) (hP₂ : ShiftedFaces P) (hP₃ : FacesExtendTo P (2*s))
    (hX₁ : X⊆P) (hX₂ : ShiftedFaces X) (hX₃ : ∀ C∈X,C.card=q) :
    X.card ≤ ∑ B∈prefixMarkers P (2*s),
      if B.card ≤ q then (spectralProjection X q s B.card).card else 0 := by
  have hsub : X⊆P.filter (fun C=>C.card ≤ 2*s) := fun C hC=>Finset.mem_filter.mpr
    ⟨hX₁ hC,(hX₃ C hC).trans_le hq⟩
  rw [boundedFaces_partition P _ hP₁ hP₂ hP₃] at hsub
  have E : X ⊆ (prefixMarkers P (2*s)).biUnion
      (fun B=>(markerInterval (2*s) B).filter (fun C=>C∈X ∧ C.card=q)) := by
    intro C hC
    obtain ⟨B,hB,h⟩ := Finset.mem_biUnion.mp (hsub hC)
    exact Finset.mem_biUnion.mpr ⟨B,hB,Finset.mem_filter.mpr ⟨h,hC,hX₃ C hC⟩⟩
  refine ((Finset.card_le_card E).trans Finset.card_biUnion_le).trans ?_
  exact Finset.sum_le_sum fun B hB=>markerInterval_member_card_le hX₂ hB

#print axioms spectral_marker_count_bound
end HTTrees
