module

public import HTTrees.TreeBranchOrderedList
public import HTTrees.ExteriorTransitionMiddle

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {n : ℕ}

theorem ordered_branch_ambient_depth {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (v : Fin n) [Fintype (BranchIndex G v)] [DecidableEq (BranchIndex G v)]
    {C : Finset (Fin n)} {k : ℕ} (hm : MinRankOn G Finset.univ (2*k+4))
    (a : Fin n → ℚ) (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0)
    (horder : Independent G C ∨ ∃ (r : Fin n) (S : Finset (Fin n)), Independent G S ∧ S⊆C ∧
      ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C)
    (imageCase : Bool) {E : Finset (Fin n)}
    (hE : E∈branchDeletingDomains G (Finset.univ.erase v) (branchOrderedNeighbors hG v)) :
    (transitionBranchAmbient G a imageCase E).HasDepth (2*k+2) := by
  have H := branchOrderedDomains_minRank hG v hm hE
  obtain ⟨hK,hI⟩ := covector_ordered_support_depth hG H a ha
    (fun _ hx => han _ (Finset.mem_inter.mp hx).2) horder
  cases imageCase
  · exact hK
  · exact hI

theorem ordered_branch_support_zero {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (v : Fin n) [Fintype (BranchIndex G v)] {C : Finset (Fin n)}
    (hCJ : C⊆outsideClosed G Finset.univ v) (a : Fin n → ℚ) (ha : ∀ x∉C, a x=0) :
    (∀ x∉Finset.univ.erase v, a x=0) ∧ (∀ x∈branchOrderedNeighbors hG v,a x=0) := by
  refine ⟨fun x hx => ha x (fun Hx => hx ?_),fun x hx => ha x (fun Hx => ?_)⟩
  · exact Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp (hCJ Hx)).2.1,Finset.mem_univ _⟩
  · exact (mem_outsideClosed.mp (hCJ Hx)).2.2 ((mem_branchOrderedNeighbors_iff hG v).mp hx)

theorem ordered_transition_middle_cut {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (v : Fin n) [Fintype (BranchIndex G v)] [DecidableEq (BranchIndex G v)]
    {C : Finset (Fin n)} {k : ℕ} (hk : 0<k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset (Fin n))}
    (hF : ∀ s∈F, s∈degreeFaces G Finset.univ (k+2)) (hI : Intersecting F)
    (a : Fin n → ℚ) (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0)
    (horder : Independent G C ∨ ∃ (r : Fin n) (S : Finset (Fin n)), Independent G S ∧ S⊆C ∧
      ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C)
    (imageCase : Bool) (hCJ : imageCase=true → C⊆outsideClosed G Finset.univ v)
    (hX₀ : (∀ x∉outsideClosed G Finset.univ v, a x=0) ∨
      ExactAt (contraction a) (degreeSpace G (outsideClosed G Finset.univ v) (k+1))
        (degreeSpace G (outsideClosed G Finset.univ v) (k+2))) :
    let J := outsideClosed G Finset.univ v
    let A := ExteriorAmbient.forestImage G J a
    let B := ExteriorAmbient.forestKernel G J a
    let X := transitionX F v a
    let X₀ := transitionX₀ G Finset.univ F v a k
    let Y := transitionV F v a
    let l := branchOrderedNeighbors hG v
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X₀ : ℚ)≤A.cutMass (k+1) (k+1) s ∧
      ((Module.finrank ℚ X-Module.finrank ℚ X₀ : ℕ) : ℚ)≤
        ((branchDeletingDomains G (Finset.univ.erase v) l).map (fun E =>
          (transitionBranchAmbient G a imageCase E).cutMass k (k+2) s)).sum ∧
      (Module.finrank ℚ Y : ℚ)≤B.cutMass (k+1) (k+1) (1-s) := by
  obtain ⟨hn,_,_,hB,hA⟩ := transition_H_J_depth hG (Finset.mem_univ v) k hm a ha han horder
  exact exterior_transition_middle_cut hk hF hI v a hn imageCase (branchOrderedNeighbors hG v)
    (erase_sdiff_branchOrderedNeighbors hG v) hX₀
    (fun h => (ordered_branch_support_zero hG v (hCJ h) a ha).1)
    (fun h => (ordered_branch_support_zero hG v (hCJ h) a ha).2) hA hB
    (fun _ h => ordered_branch_ambient_depth hG v hm a ha han horder imageCase h)

#print axioms ordered_branch_ambient_depth
#print axioms ordered_transition_middle_cut

end HTTrees.Exterior
