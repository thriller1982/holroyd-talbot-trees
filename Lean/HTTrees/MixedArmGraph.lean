module

public import HTTrees.ForestArmModel
public import HTTrees.ForestAttachmentAnalytic

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- Unite maximal independent sets from disjoint, nonadjacent domains. -/
theorem maximalIn_biUnion {G : SimpleGraph V} (s : Finset I) (D U : I → Finset V)
    (hu : ∀ i ∈ s, MaximalIn G (D i) (U i))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ D i, ∀ v ∈ D j, ¬ G.Adj u v) :
    MaximalIn G (s.biUnion D) (s.biUnion U) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨i,hi,(hu i hi).1 hv⟩
  · intro u hu' v hv' hne
    obtain ⟨i,hi,hu'⟩ := Finset.mem_biUnion.mp (show u ∈ s.biUnion U from hu')
    obtain ⟨j,hj,hv'⟩ := Finset.mem_biUnion.mp (show v ∈ s.biUnion U from hv')
    by_cases h : i = j
    · subst j
      exact (hu i hi).2.1 hu' hv' hne
    · exact ha i hi j hj h u ((hu i hi).1 hu') v ((hu j hj).1 hv')
  · intro u hu' hnu
    obtain ⟨i,hi,hu'⟩ := Finset.mem_biUnion.mp hu'
    obtain ⟨v,hv,hadj⟩ := (hu i hi).2.2 u hu'
      (fun hv => hnu (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩))
    exact ⟨v,Finset.mem_biUnion.mpr ⟨i,hi,hv⟩,hadj⟩

/-- All natural parameters sum, and the remaining branch is admissible
because an optimal set on the arms can contain every attachment root. -/
theorem mixed_arm_graph_rank {G : SimpleGraph V} (D J : Finset V) {x : V}
    (s : Finset I) (T : I → Finset V) (v : I → V)
    (k : I → ArmKind) (m : I → ℤ)
    (hf : ∀ i ∈ s, ForestArmModel G (T i) (v i) (k i) (m i))
    (hErase : D.erase x = s.biUnion T ∪ J)
    (hs : s.Nonempty)
    (hx : ∀ i ∈ s, G.Adj x (v i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, ¬ G.Adj a b)
    (hAJ : Disjoint (s.biUnion T) J)
    (hAdj : ∀ a ∈ s.biUnion T, ∀ b ∈ J, ¬ G.Adj a b)
    {M : ℤ} (hm : IsAdmissible G D M) :
    IsAdmissible G J (M - ∑ i ∈ s,m i) := by
  classical
  have H (i : I) (hi : i ∈ s) := (hf i hi).tight_with_root
  let U (i : I) : Finset V := if hi : i ∈ s then (H i hi).choose else ∅
  have hU (i : I) (hi : i ∈ s) : MaximalIn G (T i) (U i) ∧ v i ∈ U i ∧
      (U i).card = m i := by
    simpa only [U,dite_eq_left hi] using (H i hi).choose_spec
  intro u hu
  have hs' := maximalIn_biUnion s T U (fun i hi => (hU i hi).1) ha
  have ht := hs'.union_of_disconnected hu hAdj
  rw [← hErase] at ht
  have hst : MaximalIn G D (s.biUnion U ∪ u) := by
    refine ⟨ht.1.trans (Finset.erase_subset _ _),ht.2.1,?_⟩
    intro w hw hn
    by_cases hwx : w = x
    · subst w
      obtain ⟨i,hi⟩ := hs
      exact ⟨v i,Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,(hU i hi).2.1⟩),hx i hi⟩
    · exact ht.2.2 w (Finset.mem_erase.mpr ⟨hwx,hw⟩) hn
  have H' := hm _ hst
  have hdc : Disjoint (s.biUnion U) u := hAJ.mono hs'.1 hu.1
  have hUnion : (s.biUnion U).card = ∑ i ∈ s,(U i).card := by
    exact Finset.card_biUnion (fun i hi j hj hij =>
      (hd i hi j hj hij).mono (hU i hi).1.1 (hU j hj).1.1)
  have hc : ((s.biUnion U).card : ℤ) = ∑ i ∈ s,m i := by
    rw [hUnion,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i hi => (hU i hi).2.2)
  rw [Finset.card_union_of_disjoint hdc] at H'
  omega

/-- Exact series and index of a mixed family before and after the
attachment roots are deleted. -/
theorem mixed_arm_graph_factors {G : SimpleGraph V}
    (s : Finset I) (T : I → Finset V) (v : I → V)
    (k : I → ArmKind) (m : I → ℤ)
    (hf : ∀ i ∈ s, ForestArmModel G (T i) (v i) (k i) (m i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, ¬ G.Adj a b) :
    let A := s.biUnion T
    let B := s.biUnion (fun i => (T i).erase (v i))
    let a := ∑ i ∈ s,m i
    forestH G A a = (∏ i ∈ s,(k i).P) ∧ forestH G B a = (∏ i ∈ s,(k i).R) ∧
      (∑ i ∈ s,((k i).rIndex+1)) = (A.card : ℚ)-a := by
  let A := s.biUnion T
  let E := fun i => (T i).erase (v i)
  let a := ∑ i ∈ s,m i
  change forestH G A a = (∏ i ∈ s,(k i).P) ∧ forestH G (s.biUnion E) a = (∏ i ∈ s,(k i).R) ∧
    (∑ i ∈ s,((k i).rIndex+1)) = (A.card : ℚ)-a
  refine ⟨?_,?_,?_⟩
  · rw [forestH_disconnected_family G s T m hd ha]
    exact Finset.prod_congr rfl (fun i hi => (hf i hi).series)
  · have hsub i : E i ⊆ T i := Finset.erase_subset _ _
    rw [forestH_disconnected_family G s E m
      (fun i hi j hj hn => (hd i hi j hj hn).mono (hsub i) (hsub j))
      (fun i hi j hj hn u hu v hv => ha i hi j hj hn u (hsub i hu) v (hsub j hv))]
    exact Finset.prod_congr rfl (fun i hi => (hf i hi).erase_series)
  · have H : A.card = ∑ i ∈ s,(T i).card := Finset.card_biUnion hd
    rw [H,Nat.cast_sum,show (a : ℚ) = ∑ i ∈ s,(m i : ℚ) by exact_mod_cast Int.cast_sum s m,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi => (hf i hi).index.symm)

/-- The no-direct-leaf mixed branch, including the graph series, root
witnesses and admissible smaller domains. E3 remains a premise. -/
theorem mixed_arm_graph_differential {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hc : ForestCoefficientComparison G) (D J : Finset V) {x z : V}
    (hx : x ∈ D) (hz : z ∈ J) (hJ : J ⊂ D)
    (s : Finset I) (T : I → Finset V) (v : I → V)
    (k : I → ArmKind) (m : I → ℤ)
    (hf : ∀ i ∈ s, ForestArmModel G (T i) (v i) (k i) (m i))
    (hErase : D.erase x = s.biUnion T ∪ J)
    (hClosed : outsideClosed G D x = s.biUnion (fun i => (T i).erase (v i)) ∪ J.erase z)
    (hs : s.Nonempty)
    (hroot : ∀ i ∈ s, G.Adj x (v i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, ¬ G.Adj a b)
    (hAJ : Disjoint (s.biUnion T) J)
    (hAdj : ∀ a ∈ s.biUnion T, ∀ b ∈ J, ¬ G.Adj a b)
    {M : ℤ} (hm : IsAdmissible G D M)
    (IH : ∀ E : Finset V, E ⊂ D → ∀ t : ℤ, IsAdmissible G E t →
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t))) :
    SmoothNN (differentialE ((D.card : ℚ)-M) (forestH G D M)) := by
  let A := s.biUnion T
  let B := s.biUnion (fun i => (T i).erase (v i))
  let a := ∑ i ∈ s,m i
  let n := M-a
  have he : a+n = M := by dsimp [n]; omega
  have hn := mixed_arm_graph_rank D J s T v k m hf hErase hs hroot hd ha hAJ hAdj hm
  have hBA : B ⊆ A := by
    intro w hw
    obtain ⟨i,hi,hw⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_of_mem_erase hw⟩
  have hfac := mixed_arm_graph_factors s T v k m hf hd ha
  have hp := IH J hJ n hn
  have hq := IH (J.erase z) ((Finset.erase_subset _ _).trans_ssubset hJ) (n-1) (hn.erase z)
  have hhcard : ((J.erase z).card : ℚ) + 1 = J.card := by
    exact_mod_cast Finset.card_erase_add_one hz
  rw [Int.cast_sub,Int.cast_one,
    show ((J.erase z).card : ℚ)-((n : ℚ)-1) = (J.card : ℚ)-n by linarith] at hq
  have H := mixed_attached_forest hG hc D A B J hx hz hErase hClosed hBA hAJ hAdj
    s k hs a n hn hfac.1 hfac.2.1 hfac.2.2 hp hq
  simpa only [he] using H

#print axioms maximalIn_biUnion
#print axioms mixed_arm_graph_rank
#print axioms mixed_arm_graph_factors
#print axioms mixed_arm_graph_differential

end HTTrees.ForestAnalytic
