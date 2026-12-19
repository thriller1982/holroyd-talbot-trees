module

public import HTTrees.DepthTwoCases
public import HTTrees.RootedMixedBranches
public import HTTrees.ExceptionalPathDifferential

@[expose] public section

namespace HTTrees.ForestAnalytic

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem large_diameter_differential (hG : G.IsTree) (hc : ForestCoefficientComparison G)
    {r t : V} (ht : 4 ≤ G.dist r t)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ u : ℤ, IsAdmissible G E u →
      SmoothNN (differentialE ((E.card : ℚ)-u) (forestH G E u))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) := by
  classical
  obtain ⟨x,z,v,u,hz,hdz,hvx,huv,hmax⟩ :=
    exists_deepest_star_chain hG (r:=r) (t:=t) (by omega)
  rcases depthTwo_cases hG hc hz hdz hmax ⟨v,hvx,⟨u,huv⟩⟩ hm IH with hd | he
  · exact hd
  · obtain ⟨a,c,d,hac,hx,ha,hc'⟩ := he
    by_cases hLeaf : ∃ l, G.Adj l z ∧ ∀ w, G.Adj l w → w = z
    · obtain ⟨l,hlz,hlonly⟩ := hLeaf
      exact deepest_exceptional_differential hG hc hac hx ha hc' hz hdz hmax hlz hlonly hm IH
    · by_contra hgoal
      have hz_r : z ≠ r := by
        intro e
        have h := hmax t
        rw [e,SimpleGraph.dist_self] at hdz
        omega
      obtain ⟨p,⟨hpz,hdp⟩,_⟩ := existsUnique_lowerNeighbor hG hz_r
      let S := upperNeighbors G r z
      have hxS : x ∈ S := mem_upperNeighbors.mpr ⟨hz,hdz⟩
      have H (i : V) (hi : i ∈ S) :
          ∃ T : Finset V, ∃ k : ArmKind, ∃ n : ℤ,
            BranchFootprint G z i T ∧ ForestArmModel G T i k n := by
        obtain ⟨hzi,hdi⟩ := mem_upperNeighbors.mp hi
        have hmaxi (w : V) : G.dist r w ≤ G.dist r i + 2 := by
          have H := hmax w
          omega
        by_cases hdeep : ∃ j ∈ upperNeighbors G r i, (upperNeighbors G r j).Nonempty
        · rcases depthTwo_cases hG hc hzi hdi hmaxi hdeep hm IH with Hd | He
          · exact False.elim (hgoal Hd)
          · obtain ⟨b,e,f,hbe,hiB,hbL,heL⟩ := He
            obtain ⟨hpath,hboundary⟩ := deepest_exceptional_path hG hbe hiB hbL heL hzi hdi hmaxi
            have hbI : b ∈ upperNeighbors G r i := by rw [hiB]; simp
            have heI : e ∈ upperNeighbors G r i := by rw [hiB]; simp
            have hfE : f ∈ upperNeighbors G r e := by rw [heL]; simp
            have hbl := (mem_upperNeighbors.mp hbI).2
            have hel := (mem_upperNeighbors.mp heI).2
            have hfl := (mem_upperNeighbors.mp hfE).2
            have hzA : z ∉ ({i,b,e,f} : Finset V) := by
              intro H
              simp only [Finset.mem_insert,Finset.mem_singleton] at H
              rcases H with H | H | H | H
              · rw [H] at hdi; omega
              · rw [H] at hdi; omega
              · rw [H] at hdi; omega
              · rw [H] at hdi; omega
            exact ⟨{i,b,e,f},.path4,2,BranchFootprint.path_four hpath hzA hzi hboundary,
              ForestArmModel.of_path_four hpath⟩
        · have hs : (upperNeighbors G r i).Nonempty := by
            by_contra hn
            have he := Finset.not_nonempty_iff_eq_empty.mp hn
            exact hLeaf ⟨i,hzi.symm,only_parent_of_no_children hG hi he⟩
          have hl (a : V) (ha : a ∈ upperNeighbors G r i) (w : V) (hw : G.Adj w a) :
              w = i := by
            have he : upperNeighbors G r a = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp (fun h => hdeep ⟨a,ha,h⟩)
            exact only_parent_of_no_children hG ha he w hw.symm
          obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hs)
          have hStar := upperNeighbors_star hG (r:=r) (v:=i)
          have hi' : i ∉ upperNeighbors G r i := fun hi =>
            (mem_upperNeighbors.mp hi).1.ne rfl
          exact ⟨insert i (upperNeighbors G r i),.star j,1,
            BranchFootprint.star_of_leaf_children hG hi hl,
            ForestArmModel.of_star hStar (by rw [Finset.erase_insert hi',hj])⟩
      have Hall (i : V) : ∃ T : Finset V, ∃ k : ArmKind, ∃ n : ℤ,
          i ∈ S → BranchFootprint G z i T ∧ ForestArmModel G T i k n := by
        by_cases hi : i ∈ S
        · obtain ⟨T,k,n,H'⟩ := H i hi
          exact ⟨T,k,n,fun _ => H'⟩
        · exact ⟨∅,.star 0,0,fun h => False.elim (hi h)⟩
      choose T k n HH using Hall
      exact hgoal (rooted_mixed_differential hG hc hpz hdp T k n HH ⟨x,hxS⟩ hm IH)

#print axioms large_diameter_differential

end HTTrees.ForestAnalytic
