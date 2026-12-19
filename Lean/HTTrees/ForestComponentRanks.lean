module

public import HTTrees.ForestComponent
public import HTTrees.ForestRelativeDepth

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

/-- A minimum maximal independent set exists in any finite induced domain. -/
theorem exists_tight_rank (G : SimpleGraph V) (D : Finset V) :
    ∃ m, MinRankOn G D m ∧ ∃ s, MaximalIn G D s ∧ s.card = m := by
  classical
  let L := D.powerset.filter (MaximalIn G D)
  obtain ⟨s,hs⟩ := exists_maximalIn G D
  have hn : L.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1,hs⟩⟩
  obtain ⟨t,ht,H⟩ := Finset.exists_min_image L Finset.card hn
  exact ⟨t.card, fun u hu => H u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu.1,hu⟩),
    t,(Finset.mem_filter.mp ht).2,rfl⟩

theorem MaximalIn.union_of_disconnected {G : SimpleGraph V} {A B s t : Finset V}
    (hs : MaximalIn G A s) (ht : MaximalIn G B t)
    (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : MaximalIn G (A∪B) (s∪t) := by
  refine ⟨Finset.union_subset_union hs.1 ht.1,?_,?_⟩
  · intro i hi j hj hn
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact hs.2.1 hi hj hn
    · exact hc i (hs.1 hi) j (ht.1 hj)
    · exact fun H => hc j (hs.1 hj) i (ht.1 hi) H.symm
    · exact ht.2.1 hi hj hn
  · intro y hy hyn
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨z,hz,hyz⟩ := hs.2.2 y hy (fun h => hyn (Finset.mem_union_left _ h))
      exact ⟨z,Finset.mem_union_left _ hz,hyz⟩
    · obtain ⟨z,hz,hyz⟩ := ht.2.2 y hy (fun h => hyn (Finset.mem_union_right _ h))
      exact ⟨z,Finset.mem_union_right _ hz,hyz⟩

theorem MaximalIn.inter_of_disconnected {G : SimpleGraph V} {A B s : Finset V}
    (hs : MaximalIn G (A∪B) s) (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    MaximalIn G A (s∩A) ∧ MaximalIn G B (s∩B) := by
  refine ⟨⟨Finset.inter_subset_right,hs.2.1.mono Finset.inter_subset_left,?_⟩,
    ⟨Finset.inter_subset_right,hs.2.1.mono Finset.inter_subset_left,?_⟩⟩
  · intro y hy hyn
    obtain ⟨z,hzs,hyz⟩ := hs.2.2 y (Finset.mem_union_left B hy)
      (fun hys => hyn (Finset.mem_inter.mpr ⟨hys,hy⟩))
    exact ⟨z,Finset.mem_inter.mpr ⟨hzs,(Finset.mem_union.mp (hs.1 hzs)).resolve_right
      (fun hzB => hc y hy z hzB hyz)⟩,hyz⟩
  · intro y hy hyn
    obtain ⟨z,hzs,hyz⟩ := hs.2.2 y (Finset.mem_union_right A hy)
      (fun hys => hyn (Finset.mem_inter.mpr ⟨hys,hy⟩))
    exact ⟨z,Finset.mem_inter.mpr ⟨hzs,(Finset.mem_union.mp (hs.1 hzs)).resolve_left
      (fun hzA => hc z hzA y hy hyz.symm)⟩,hyz⟩

namespace ForestAnalytic

theorem admissible_component_split {G : SimpleGraph V} {A B : Finset V} (hd : Disjoint A B)
    (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) {m : ℤ} (hm : IsAdmissible G (A∪B) m) :
    ∃ a b : ℤ, a+b=m ∧ IsAdmissible G A a ∧ IsAdmissible G B b := by
  obtain ⟨k,hk,s,hs,hsc⟩ := exists_tight_rank G A
  obtain ⟨l,hl,t,ht,htc⟩ := exists_tight_rank G B
  have hst := hs.union_of_disconnected ht hc
  have H := hm (s∪t) hst
  rw [Finset.card_union_of_disjoint (hd.mono hs.1 ht.1),hsc,htc] at H
  refine ⟨k,m-k,by omega,hk,?_⟩
  intro u hu
  have H' := hl u hu
  omega

/-- Reduction of the forest differential inequality to two disconnected
induced components with arbitrary integer normalization. -/
theorem differential_of_disconnected {G : SimpleGraph V} {A B : Finset V}
    (hd : Disjoint A B) (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) {m : ℤ}
    (hm : IsAdmissible G (A∪B) m) (hG : G.IsAcyclic)
    (hA : ∀ n : ℤ, IsAdmissible G A n →
      SmoothNN (differentialE ((A.card : ℚ)-n) (forestH G A n)))
    (hB : ∀ n : ℤ, IsAdmissible G B n →
      SmoothNN (differentialE ((B.card : ℚ)-n) (forestH G B n))) :
    SmoothNN (differentialE (((A∪B).card : ℚ)-m) (forestH G (A∪B) m)) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := admissible_component_split hd hc hm
  rw [forestH_disjoint_union G hd hc,Finset.card_union_of_disjoint hd,Nat.cast_add,Int.cast_add]
  rw [show (A.card : ℚ) + (B.card : ℚ) - ((a : ℚ) + (b : ℚ)) =
    ((A.card : ℚ)-a)+((B.card : ℚ)-b) by ring,differentialE_product]
  exact ((hA a ha).mul_coeffNN (coeffNN_forestH hG hb)).add
    ((coeffNN_forestH hG ha).mul_smooth (hB b hb))

#print axioms differential_of_disconnected

end ForestAnalytic
end HTTrees
