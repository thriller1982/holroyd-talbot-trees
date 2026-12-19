module

public import HTTrees.BranchFootprint
public import HTTrees.MixedArmGraph

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Once the children have a one-boundary-edge footprint, their
components and the remaining parent component have exactly the
deletion partition used by the differential estimates. -/
theorem rooted_mixed_partition (hG : G.IsTree) {r x z : V}
    (hz : G.Adj z x) (hdz : G.dist r z + 1 = G.dist r x)
    (T : V → Finset V)
    (hf : ∀ i ∈ upperNeighbors G r x, BranchFootprint G x i (T i)) :
    let s := upperNeighbors G r x
    let A := s.biUnion T
    let B := s.biUnion (fun i => (T i).erase i)
    let J := Finset.univ \ insert x A
    z ∈ J ∧ Finset.univ.erase x = A ∪ J ∧
      outsideClosed G Finset.univ x = B ∪ J.erase z ∧ Disjoint A J ∧
      (∀ a ∈ A, ∀ b ∈ J, ¬ G.Adj a b) := by
  classical
  let s := upperNeighbors G r x
  let A := s.biUnion T
  let B := s.biUnion (fun i => (T i).erase i)
  let J := Finset.univ \ insert x A
  change z ∈ J ∧ Finset.univ.erase x = A ∪ J ∧
      outsideClosed G Finset.univ x = B ∪ J.erase z ∧ Disjoint A J ∧
      (∀ a ∈ A, ∀ b ∈ J, ¬ G.Adj a b)
  have memJ (u : V) : u ∈ J ↔ u ≠ x ∧ u ∉ A := by simp [J]
  have hax : x ∉ A := by
    intro H
    obtain ⟨i,hi,H⟩ := Finset.mem_biUnion.mp H
    exact (hf i hi).parent_notMem H
  have haz : z ∉ A := by
    intro H
    obtain ⟨i,hi,H⟩ := Finset.mem_biUnion.mp H
    have H' := ((hf i hi).boundary z H x (hf i hi).parent_notMem hz.symm).1
    have h := (mem_upperNeighbors.mp hi).2
    rw [← H'] at h
    omega
  have hzJ : z ∈ J := (memJ z).2 ⟨hz.ne,haz⟩
  refine ⟨hzJ,?_,?_,Finset.disjoint_left.mpr (fun u hu hu' => (memJ u).1 hu' |>.2 hu),?_⟩
  · ext u
    rw [Finset.mem_erase,Finset.mem_union,memJ]
    simp only [Finset.mem_univ,and_true]
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun ha => ⟨h,ha⟩),
      fun h => h.elim (fun ha he => hax (he ▸ ha)) And.left⟩
  · ext u
    rw [mem_outsideClosed,Finset.mem_union,Finset.mem_erase,memJ]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hn,hno⟩
      by_cases ha : u ∈ A
      · obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp ha
        refine Or.inl (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_erase.mpr ⟨?_,hu⟩⟩)
        intro he
        exact hno (he.symm ▸ (hf i hi).adj)
      · exact Or.inr ⟨fun he => hno (he.symm ▸ hz.symm),hn,ha⟩
    · rintro (hb | ⟨hnz,hnx,hna⟩)
      · obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
        refine ⟨fun e => (hf i hi).parent_notMem (e ▸ hu),fun he => ?_⟩
        exact hne ((hf i hi).boundary u hu x (hf i hi).parent_notMem he).1
      · refine ⟨hnx,fun he => ?_⟩
        have hLvl := other_neighbor_level hG hz hdz he.symm hnz
        have hi : u ∈ s := mem_upperNeighbors.mpr ⟨he,hLvl.symm⟩
        exact hna (Finset.mem_biUnion.mpr ⟨u,hi,(hf u hi).root_mem⟩)
  · intro a ha b hb he
    obtain ⟨i,hi,hA⟩ := Finset.mem_biUnion.mp ha
    have hB := (memJ b).1 hb
    exact hB.1 ((hf i hi).boundary a hA b
      (fun hv => hB.2 (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)) he.symm).2

open ForestAnalytic

theorem rooted_mixed_differential (hG : G.IsTree) (hc : ForestCoefficientComparison G)
    {r x z : V} (hz : G.Adj z x) (hdz : G.dist r z + 1 = G.dist r x)
    (T : V → Finset V) (k : V → ArmKind) (m : V → ℤ)
    (hf : ∀ i ∈ upperNeighbors G r x, BranchFootprint G x i (T i) ∧
      ForestArmModel G (T i) i (k i) (m i))
    (hs : (upperNeighbors G r x).Nonempty)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ t : ℤ, IsAdmissible G E t →
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) := by
  classical
  let s := upperNeighbors G r x
  let J := Finset.univ \ insert x (s.biUnion T)
  have h := rooted_mixed_partition hG hz hdz T (fun i hi => (hf i hi).1)
  change z ∈ J ∧ Finset.univ.erase x = s.biUnion T ∪ J ∧
    outsideClosed G Finset.univ x = s.biUnion (fun i => (T i).erase i) ∪ J.erase z ∧
    Disjoint (s.biUnion T) J ∧ _ at h
  obtain ⟨hzJ,hE,hC,hAJ,hAdj⟩ := h
  have hxJ : x ∉ J := by simp [J]
  have hJ : J ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun e => hxJ (e.symm ▸ Finset.mem_univ _)⟩
  exact mixed_arm_graph_differential hG.isAcyclic hc Finset.univ J (Finset.mem_univ x) hzJ hJ
    s T id k m (fun i hi => (hf i hi).2) hE hC hs
    (fun i hi => (hf i hi).1.adj)
    (fun i hi j hj hn => (hf i hi).1.disjoint (hf j hj).1 hn)
    (fun i hi j hj hn _ ha _ hb => (hf i hi).1.no_cross (hf j hj).1 hn ha hb)
    hAJ hAdj hm IH

#print axioms rooted_mixed_partition
#print axioms rooted_mixed_differential

end HTTrees
