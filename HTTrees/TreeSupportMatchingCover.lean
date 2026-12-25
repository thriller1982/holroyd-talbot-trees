module

public import HTTrees.RootedTreeLevels

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type*} [DecidableEq V]

/-- Unordered edges, represented by two-element finite sets. -/
def MatchingOn (G : SimpleGraph V) (D : Finset V) (M : Finset (Finset V)) : Prop :=
  (∀ E∈M, ∃ u∈D, ∃ v∈D, G.Adj u v ∧ E={u,v}) ∧
  (↑M : Set (Finset V)).PairwiseDisjoint id

def VertexCoverOn (G : SimpleGraph V) (D C : Finset V) : Prop :=
  C⊆D ∧ ∀ u∈D, ∀ v∈D, G.Adj u v → u∈C ∨ v∈C

/-- Among the vertices incident to an induced edge, the deepest one
has exactly one induced neighbor. Isolated vertices play no role. -/
theorem tree_subset_has_leaf_of_edge {G : SimpleGraph V} (hG : G.IsTree)
    {D : Finset V} {s t : V} (hs : s∈D) (ht : t∈D) (hst : G.Adj s t) :
    ∃ u∈D, ∃ v∈D, G.Adj u v ∧ ∀ w∈D, G.Adj u w → w=v := by
  classical
  let A := D.filter (fun u => ∃ v∈D, G.Adj u v)
  have H : A.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,⟨s,hs,hst.symm⟩⟩⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image A (G.dist s) H
  obtain ⟨huD,v,hvD,huv⟩ := Finset.mem_filter.mp hu
  have hn : u≠s := by
    intro e
    -- use the specific endpoint, whose distance from s is one
    have B := hmax t (Finset.mem_filter.mpr ⟨ht,⟨s,hs,hst.symm⟩⟩)
    rw [e,SimpleGraph.dist_self,SimpleGraph.dist_eq_one_iff_adj.mpr hst] at B
    omega
  obtain ⟨z,hz,hunique⟩ := existsUnique_lowerNeighbor hG (r:=s) hn
  have lower (w : V) (hw : w∈D) (H : G.Adj u w) : w=z := by
    have hd := hmax w (Finset.mem_filter.mpr ⟨hw,⟨u,huD,H.symm⟩⟩)
    apply hunique
    rcases hG.dist_eq_dist_add_one_of_adj s H with E|E
    · exact ⟨H.symm,E.symm⟩
    · omega
  exact ⟨u,huD,v,hvD,huv,fun w hw h => (lower w hw h).trans (lower v hvD huv).symm⟩

/-- Greedy leaf removal: either there are k disjoint edges on D
or fewer than k vertices cover all edges on D. -/
theorem tree_matching_or_small_cover {G : SimpleGraph V} (hG : G.IsTree)
    (D : Finset V) (k : ℕ) :
    (∃ M, MatchingOn G D M ∧ M.card=k) ∨
    (∃ C, VertexCoverOn G D C ∧ C.card<k) := by
  classical
  induction k generalizing D with
  | zero =>
    exact Or.inl ⟨∅,⟨by simp,by simp⟩,by simp⟩
  | succ k ih =>
    by_cases h : ∃ u∈D, ∃ v∈D, G.Adj u v
    · obtain ⟨s,hs,t,ht,hst⟩ := h
      obtain ⟨u,hu,v,hv,huv,Leaf⟩ := tree_subset_has_leaf_of_edge hG hs ht hst
      let D' := (D.erase u).erase v
      have subD : D'⊆D := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      rcases ih D' with ⟨M,⟨hEdges,hDisj⟩,hM⟩|⟨C,⟨hSub,hCover⟩,hC⟩
      · let e : Finset V := {u,v}
        have hApart (f : Finset V) (hf : f∈M) : Disjoint e f := by
          obtain ⟨a,ha,b,hb,hab,rfl⟩ := hEdges f hf
          have ha' := Finset.mem_erase.mp ha
          have hb' := Finset.mem_erase.mp hb
          have ha'' := Finset.mem_erase.mp ha'.2
          have hb'' := Finset.mem_erase.mp hb'.2
          apply Finset.disjoint_left.mpr
          intro w hw hwb
          simp only [e,Finset.mem_insert,Finset.mem_singleton] at hw hwb
          rcases hw with rfl|rfl <;> rcases hwb with H|H
          · exact ha''.1 H.symm
          · exact hb''.1 H.symm
          · exact ha'.1 H.symm
          · exact hb'.1 H.symm
        have hFresh : e∉M := by
          intro he
          exact (Finset.disjoint_left.mp (hApart e he)) (a:=u) (by simp [e]) (by simp [e])
        refine Or.inl ⟨insert e M, ⟨?_,?_⟩, by rw [Finset.card_insert_of_notMem hFresh,hM]⟩
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl|hf
          · exact ⟨u,hu,v,hv,huv,rfl⟩
          · obtain ⟨a,ha,b,hb,hab,hf⟩ := hEdges f hf
            exact ⟨a,subD ha,b,subD hb,hab,hf⟩
        · intro a ha b hb hn
          rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
          · exact (hn rfl).elim
          · exact hApart b hb
          · exact (hApart a ha).symm
          · exact hDisj ha hb hn
      · refine Or.inr ⟨insert v C,⟨?_,?_⟩,?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨hv,hSub.trans subD⟩
        · intro a ha b hb hab
          by_cases hav : a=v
          · exact Or.inl (hav ▸ Finset.mem_insert_self _ _)
          by_cases hbv : b=v
          · exact Or.inr (hbv ▸ Finset.mem_insert_self _ _)
          have hau : a≠u := by
            intro eq
            exact hbv (Leaf b hb (eq ▸ hab))
          have hbu : b≠u := by
            intro eq
            exact hav (Leaf a ha (eq ▸ hab.symm))
          have ha' : a∈D' := Finset.mem_erase.mpr ⟨hav,Finset.mem_erase.mpr ⟨hau,ha⟩⟩
          have hb' : b∈D' := Finset.mem_erase.mpr ⟨hbv,Finset.mem_erase.mpr ⟨hbu,hb⟩⟩
          exact (hCover a ha' b hb' hab).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
        · have Cb := Finset.card_insert_le (a:=v) (s:=C)
          omega
    · refine Or.inr ⟨∅,⟨Finset.empty_subset _,?_⟩,by simp⟩
      intro u hu v hv huv
      exact (h ⟨u,hu,v,hv,huv⟩).elim

#print axioms tree_matching_or_small_cover

end HTTrees.Exterior
