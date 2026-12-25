module

public import HTTrees.IntervalFaces
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace HTTrees

def prefixMarkers (P : Finset (Finset ℕ)) (m : ℕ) : Finset (Finset ℕ) :=
  P.filter fun B => B.card ≤ m ∧ Disjoint B (Finset.range (m-B.card+1))

def markerInterval (m : ℕ) (B : Finset ℕ) : Finset (Finset ℕ) :=
  (Finset.range (m-B.card)).powerset.image fun A => B ∪ A

private theorem markerInterval_canonical {P : Finset (Finset ℕ)} {m : ℕ} {B s : Finset ℕ}
    (hB : B ∈ prefixMarkers P m) (hs : s ∈ markerInterval m B) :
    CanonicalMarker m s (m-B.card) B := by
  obtain ⟨_,hcard,hdis⟩ := Finset.mem_filter.mp hB
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hs
  have hAs := Finset.mem_powerset.mp hA
  have hds := hdis.mono_right (Finset.range_subset_range.mpr (Nat.le_succ _))
  refine ⟨by omega,?_,hdis⟩
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · intro hi
    exact ⟨Or.inl hi,Finset.disjoint_left.mp hds hi⟩
  · rintro ⟨h | h, hn⟩
    · exact h
    · exact False.elim (hn (hAs h))

/-- The interval decomposition is genuinely disjoint: two distinct
markers cannot give the same face. -/
theorem markerIntervals_pairwise_disjoint (P : Finset (Finset ℕ)) (m : ℕ) :
    (↑(prefixMarkers P m) : Set (Finset ℕ)).PairwiseDisjoint (markerInterval m) := by
  intro B hB C hC hne
  apply Finset.disjoint_left.mpr
  intro s hB' hC'
  exact hne (canonicalMarker_unique (markerInterval_canonical hB hB')
    (markerInterval_canonical hC hC')).2

/-- Shifted complexes with no facet of size below m have the canonical
interval partition of their faces of size at most m. -/
theorem boundedFaces_partition (P : Finset (Finset ℕ)) (m : ℕ)
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hExt : FacesExtendTo P m) :
    P.filter (fun s => s.card ≤ m) = (prefixMarkers P m).biUnion (markerInterval m) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsP,hsC⟩ := Finset.mem_filter.mp hs
    obtain ⟨k,hk⟩ := exists_canonicalMarker m s hsC
    let B := s \ Finset.range k
    have H : k + B.card = m := hk.1
    have hkb : k = m-B.card := by omega
    have hB : B ∈ prefixMarkers P m := Finset.mem_filter.mpr
      ⟨hdown s hsP Finset.sdiff_subset,by omega,hkb ▸ hk.2.2⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨B,hB,Finset.mem_image.mpr ⟨s ∩ Finset.range k, ?_, canonicalMarker_tail_union hk⟩⟩
    apply Finset.mem_powerset.mpr
    simpa [← hkb] using (Finset.inter_subset_right (s₁ := s) (s₂ := Finset.range k))
  · intro hs
    obtain ⟨B,hB,hBs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hBP,hc,hdis⟩ := Finset.mem_filter.mp hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hBs
    have hA' := Finset.mem_powerset.mp hA
    have hds := hdis.mono_right (Finset.range_subset_range.mpr (Nat.le_succ _))
    apply Finset.mem_filter.mpr
    refine ⟨marker_all_subsets hdown hshift hExt hBP (by omega) hds hA',?_⟩
    have ha := Finset.card_le_card hA'
    rw [Finset.card_range] at ha
    have hsum := Finset.card_union_le B A
    omega

#print axioms boundedFaces_partition

end HTTrees
