module

public import HTTrees.SpectralProjectionMonotone
public import HTTrees.CrossPrefixProjection
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace HTTrees

def spectralTail (m j : ℕ) := Finset.Ico m (m+j)

def shiftedRestriction (P : Finset (Finset ℕ)) (m j : ℕ) :=
  (Finset.range m).powerset.filter (fun A=>A∪spectralTail m j∈P)

def spectralProjection (P : Finset (Finset ℕ)) (q s j : ℕ) :=
  deletionOn (shiftedRestriction P (2*s-j) j) (2*s-j) (q-j)

theorem shiftedRestriction_shifted {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    (m j : ℕ) : ShiftedFaces (shiftedRestriction P m j) := by
  intro A hA x y hxy hy hx
  obtain ⟨hsub,hP'⟩ := Finset.mem_filter.mp hA
  have sA := Finset.mem_powerset.mp hsub
  have yr := Finset.mem_range.mp (sA hy)
  have xr : x<m := hxy.trans yr
  have hxyB : x∉spectralTail m j := by simp [spectralTail,not_le_of_gt xr]
  have hyB : y∉spectralTail m j := by simp [spectralTail,not_le_of_gt yr]
  have h := hP _ hP' hxy (Finset.mem_union_left _ hy)
    (fun z=>(Finset.mem_union.mp z).elim hx hxyB)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr xr,(Finset.erase_subset _ _).trans sA⟩),?_⟩
  have E : (A∪spectralTail m j).erase y=A.erase y∪spectralTail m j := by
    ext z
    simp only [Finset.mem_union,Finset.mem_erase]
    constructor
    · rintro ⟨hne,hz | hz⟩
      · exact Or.inl ⟨hne,hz⟩
      · exact Or.inr hz
    · rintro (⟨hne,hz⟩ | hz)
      · exact ⟨hne,Or.inl hz⟩
      · exact ⟨fun e=>hyB (e ▸ hz),Or.inr hz⟩
  rw [E,←Finset.insert_union] at h
  exact h

theorem spectralTail_succ (m j : ℕ) :
    spectralTail m (j+1)=insert m (spectralTail (m+1) j) := by
  ext x
  simp only [spectralTail,Finset.mem_Ico,Finset.mem_insert]
  omega

theorem spectralProjection_mem {P : Finset (Finset ℕ)} {q s j : ℕ} {A : Finset ℕ} :
    A∈spectralProjection P q s j ↔
      A∈(Finset.range (2*s-j)).powersetCard (q-j) ∧ A∪spectralTail (2*s-j) j∈P := by
  simp only [spectralProjection,deletionOn,shiftedRestriction,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · exact fun h=>⟨h.1,h.2.2⟩
  · exact fun h=>⟨h.1,(Finset.mem_powersetCard.mp h.1).1,h.2⟩

theorem spectralProjection_next_eq_link (P : Finset (Finset ℕ)) {q s j : ℕ} (_hj : j+1  ≤  2*s) :
    let m := 2*s-(j+1)
    spectralProjection P q s (j+1)=linkOn (shiftedRestriction P (m+1) j) m (q-(j+1)) := by
  intro m
  ext A
  rw [spectralProjection_mem,linkOn,Finset.mem_filter,shiftedRestriction,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨hA,h⟩
    refine ⟨hA,Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (by omega),
      (Finset.mem_powersetCard.mp hA).1.trans (Finset.range_subset_range.mpr (by omega))⟩,?_⟩
    rw [spectralTail_succ,Finset.union_insert,←Finset.insert_union] at h
    exact h
  · rintro ⟨hA,_,h⟩
    refine ⟨hA,?_⟩
    rw [spectralTail_succ,Finset.union_insert,←Finset.insert_union]
    exact h

def spectralDensity (P : Finset (Finset ℕ)) (q s j : ℕ) : ℚ :=
  (spectralProjection P q s j).card/(2*s-j).choose (q-j)

theorem spectralDensity_step {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {q s j : ℕ} (hs : 2  ≤  s) (hq : q  ≤  s+1) (hj : j+1  ≤  q) :
    spectralDensity P q s (j+1)  ≤  spectralDensity P q s j := by
  let m := 2*s-(j+1)
  have hm : 2*s-j=m+1 := by dsimp [m]; omega
  have E := spectralProjection_next_eq_link (q:=q) P (by omega : j+1 ≤ 2*s)
  change spectralProjection P q s (j+1)=linkOn (shiftedRestriction P (m+1) j) m (q-(j+1)) at E
  have hR : q-(j+1) < m := by dsimp [m]; omega
  have hR' : q-(j+1)+1=q-j := by omega
  have H := linkOn_density_le (shiftedRestriction_shifted hP (m+1) j) hR
  unfold spectralDensity
  rw [E,hm]
  change ((linkOn (shiftedRestriction P (m+1) j) m (q-(j+1))).card:ℚ)/m.choose (q-(j+1)) ≤ _
  simpa only [spectralProjection,hm,hR'] using H

theorem spectralProjection_cross {P Q : Finset (Finset ℕ)} (hQ : ShiftedFaces Q)
    {q s j e : ℕ} (hj : j ≤ s) (hjq : j ≤ q) (hq : q<s+e)
    (hPQ : ∀ A∈P, ∀ B∈Q, e ≤ (A∩B).card) :
    ∀ A∈spectralProjection P s s j, ∀ B∈spectralProjection Q q s j, e ≤ (A∩B).card := by
  intro A hA B hB
  obtain ⟨hA,hAP⟩ := spectralProjection_mem.mp hA
  obtain ⟨hB,hBQ⟩ := spectralProjection_mem.mp hB
  have E := (Finset.mem_powersetCard.mp hA).2
  have F := (Finset.mem_powersetCard.mp hB).2
  refine projected_cross_of_shifted (m:=2*s-j) (j:=j) hQ e hPQ hAP hBQ ?_ ?_ ?_
  · simp [spectralTail]
  · intro b hb
    exact (Finset.mem_Ico.mp hb).1
  · omega

#print axioms spectralProjection_cross
#print axioms spectralDensity_step
#print axioms spectralProjection_next_eq_link
end HTTrees
