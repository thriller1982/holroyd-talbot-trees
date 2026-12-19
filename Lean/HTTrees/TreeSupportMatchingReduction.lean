module

public import HTTrees.TreeLargeCounterexampleWindow
public import HTTrees.TreeSupportMatchingStructure
public import HTTrees.TreeSupportMatchingCover

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {V : Type} [LinearOrder V] [Fintype V]

noncomputable def subsetEdges (G : SimpleGraph V) (D : Finset V) : Finset (Finset V) :=
  D.biUnion fun u => ((fractionalNeighbors G u)∩D).image fun v => {u,v}

theorem subsetEdges_card_of_cover {G : SimpleGraph V} {D C : Finset V}
    (hC : VertexCoverOn G D C) {b : ℕ}
    (hb : ∀ u∈C, ((fractionalNeighbors G u)∩D).card≤b) :
    (subsetEdges G D).card≤C.card*b := by
  classical
  let f (u : V) : Finset (Finset V) := ((fractionalNeighbors G u)∩D).image fun v => {u,v}
  have inc : subsetEdges G D⊆C.biUnion f := by
    intro E hE
    obtain ⟨u,hu,E'⟩ := Finset.mem_biUnion.mp hE
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp E'
    obtain ⟨hvN,hvD⟩ := Finset.mem_inter.mp hv
    have e := mem_fractionalNeighbors.mp hvN
    rcases hC.2 u hu v hvD e with h|h
    · exact Finset.mem_biUnion.mpr ⟨u,h,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_image.mpr ⟨u,?_,?_⟩⟩
      · exact Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr e.symm,hu⟩
      · exact Finset.pair_comm _ _
  calc
    _ ≤ (C.biUnion f).card := Finset.card_le_card inc
    _ ≤ ∑ u∈C,(f u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u∈C,b := Finset.sum_le_sum fun u hu => Finset.card_image_le.trans (hb u hu)
    _ = _ := by simp

/-- Under M1's scalar hypotheses, failure to obtain four disjoint
support edges leaves only a forest with at most nine support edges
(at most three in the lower scalar range). -/
theorem matching_support_sparse_or_four {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (ht : (362/1000:ℚ)≤c1T G r) (ht' : c1T G r≤templateR-(35/100)/(r:ℚ))
    (hQ : c1Q G r ≤ (145/100*c1T G r+75625/1000000)/(7753125/10000000)+(48/100)/(r:ℚ)) :
    (∀ v, (leavesAt G Finset.univ v).card≤2) ∧
    (∀ v∈supportVertices G, (leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0) ∧
    ((∃ M, MatchingOn G (supportVertices G) M ∧ M.card=4) ∨
      ((subsetEdges G (supportVertices G)).card≤9 ∧
        (c1T G r≤372/1000 → (subsetEdges G (supportVertices G)).card≤3))) := by
  let δ := matchingDelta (r:ℚ) (c1T G r)
  have rn : (62:ℚ)≤r := by exact_mod_cast hr
  obtain ⟨dl,dm,du⟩ := matching_delta_bounds rn ht ht'
  have Q : c1Q G r≤1-δ := by
    unfold δ matchingDelta matchingDeltaStar
    linarith only [hQ]
  obtain ⟨h2,hIso,h3,h1⟩ := matching_support_sharp_caps hG hr hm dl (dm.trans du.le) Q ht
  refine ⟨h2,hIso,?_⟩
  rcases tree_matching_or_small_cover hG (supportVertices G) 4 with M|⟨C,hC,hCard⟩
  · exact Or.inl M
  refine Or.inr ⟨?_,?_⟩
  · apply (subsetEdges_card_of_cover hC (fun u hu => h3 u (hC.1 hu))).trans
    omega
  · intro h
    have U : (48/100:ℚ)/(r:ℚ)≤(48/100)/62 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) rn
    have dlo : (1989/10000:ℚ)<δ := by
      unfold δ matchingDelta matchingDeltaStar
      linarith only [h,U]
    apply (subsetEdges_card_of_cover hC (fun u hu => h1 u (hC.1 hu) dlo)).trans
    omega

set_option maxHeartbeats 1500000 in
/-- The actual high-rank counterexample is in the sparse-support case
unless it already has the desired four disjoint edges. -/
theorem tree_large_counterexample_support_cases {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hr : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) :
    (∀ v, (leavesAt G Finset.univ v).card≤2) ∧
    (∀ v∈supportVertices G, (leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0) ∧
    ((∃ M, MatchingOn G (supportVertices G) M ∧ M.card=4) ∨
      ((subsetEdges G (supportVertices G)).card≤9 ∧
        (c1T G r≤372/1000 → (subsetEdges G (supportVertices G)).card≤3))) := by
  obtain ⟨r62,a0,a1,_,_,_,q3,_⟩ :=
    tree_large_counterexample_window hG hr hm hReplay v hF hI hSM
  have adm : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have rp : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have E : (44/100:ℚ)/(r:ℚ)≤(48/100)/(r:ℚ) := div_le_div_of_nonneg_right (by norm_num) rp.le
  exact matching_support_sparse_or_four hG r62 adm a0.le a1 (q3.le.trans (add_le_add le_rfl E))

#print axioms subsetEdges_card_of_cover
#print axioms matching_support_sparse_or_four
#print axioms tree_large_counterexample_support_cases

end HTTrees.Exterior
