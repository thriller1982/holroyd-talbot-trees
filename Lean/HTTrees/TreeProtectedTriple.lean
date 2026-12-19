module

public import HTTrees.TreeMatchingLeafPairs
public import HTTrees.TreeInitialPairAssemble
public import HTTrees.TreeSecondStartAssemble
public import HTTrees.TreeLeafCompression
public import HTTrees.TreeSupportRankMono

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover

/-- Compress without losing a counterexample, and choose a first pair maximizing
the two-leaf rank among the four disjoint support edges. A second pair can
therefore be used with the second-contraction initial estimate. -/
theorem protected_triple_start {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hBad : (maxStar G r:ℚ)<F.card) :
    ∃ B, B.card=F.card ∧ UniformIndependent G r B ∧ Intersecting B ∧
      ∃ (p q x y p' q' x' y' p₃ q₃ x₃ y₃ : Fin n),
        SupportEdge G Finset.univ p q x y ∧
        SupportEdge G Finset.univ p' q' x' y' ∧ SupportEdge G Finset.univ p₃ q₃ x₃ y₃ ∧
        Disjoint ({p,q,x,y}:Finset (Fin n)) {p₃,q₃,x₃,y₃} ∧
        Disjoint ({p',q',x',y'}:Finset (Fin n)) {p₃,q₃,x₃,y₃} ∧
        LeafAt G x p ∧ LeafAt G y q ∧ LeafAt G x' p' ∧ LeafAt G y' q' ∧
        LeafAt G x₃ p₃ ∧ LeafAt G y₃ q₃ ∧
        Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'} ∧
        LeafStable B p x ∧ LeafStable B q y ∧ LeafStable B p' x' ∧ LeafStable B q' y' ∧
        (familyContractionRank B (supportCovector {x,y}):ℚ) < (486/1000)*c1P G r ∧
        ∀ C : Finset (Fin n), ({x,y}:Finset (Fin n)) ⊆ C →
          familyContractionRank B (supportCovector {x',y'})≤familyContractionRank B (supportCovector C) ∧
          familyContractionRank B (supportCovector {x₃,y₃})≤familyContractionRank B (supportCovector C) := by
  classical
  have Hrange : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn := IsTree_four_mul_le_card hG Hrange
  have hn3 : 3≤Fintype.card (Fin n) := by omega
  obtain ⟨B,hBF,hB,hBI,hStable⟩ := tree_compress_all_leaf_supports hG.connected hn3 hF hI
  have badB : (maxStar G r:ℚ)<B.card := by rwa [hBF]
  obtain ⟨M,hM,hM4⟩ := tree_large_counterexample_has_four_support_edges hG r22 hm hReplay root hB hBI badB
  let leaf (s : Fin n) : Fin n :=
    if hs : s∈supportVertices G then Classical.choose (hStable s hs) else root
  have leaf_spec (s : Fin n) (hs : s∈supportVertices G) :
      LeafAt G (leaf s) s ∧ LeafStable B s (leaf s) := by
    simpa only [leaf,dite_eq_left hs] using Classical.choose_spec (hStable s hs)
  obtain ⟨hEdges,hDis⟩ := matching_expand_chosen_edges hG hn3 leaf (fun s hs=>(leaf_spec s hs).1) hM
  let score (E : Finset (Fin n)) : ℕ := familyContractionRank B (supportCovector (E.image leaf))
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨E,hE,hEmax⟩ := M.exists_max_image score hMne
  have hMne' : (M.erase E).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hE,hM4]; decide)
  obtain ⟨D,hD⟩ := hMne'
  obtain ⟨Dne,hDM⟩ := Finset.mem_erase.mp hD
  have hMne'' : ((M.erase E).erase D).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hD,Finset.card_erase_of_mem hE,hM4]; decide)
  obtain ⟨Z,hZ⟩ := hMne''
  obtain ⟨ZneD,hZm⟩ := Finset.mem_erase.mp hZ
  obtain ⟨ZneE,hZM⟩ := Finset.mem_erase.mp hZm
  obtain ⟨p₃,hp₃,q₃,hq₃,hpq₃,ZZ⟩ := hM.1 Z hZM
  obtain ⟨p,hp,q,hq,hpq,EE⟩ := hM.1 E hE
  obtain ⟨p',hp',q',hq',hpq',DD⟩ := hM.1 D hDM
  have ef := matching_edge_has_chosen_leaves hG hn3 leaf (fun s hs=>(leaf_spec s hs).1) hp hq hpq
  have es := matching_edge_has_chosen_leaves hG hn3 leaf (fun s hs=>(leaf_spec s hs).1) hp' hq' hpq'
  have et := matching_edge_has_chosen_leaves hG hn3 leaf (fun s hs=>(leaf_spec s hs).1) hp₃ hq₃ hpq₃
  have HdisEZ : Disjoint ({p,q,leaf p,leaf q}:Finset (Fin n)) {p₃,q₃,leaf p₃,leaf q₃} := by
    have H := hDis hE hZM ZneE.symm
    rw [EE,ZZ] at H
    simpa only [Function.onFun,Finset.image_insert,Finset.image_singleton,Finset.insert_union,Finset.singleton_union] using H
  have HdisDZ : Disjoint ({p',q',leaf p',leaf q'}:Finset (Fin n)) {p₃,q₃,leaf p₃,leaf q₃} := by
    have H := hDis hDM hZM ZneD.symm
    rw [DD,ZZ] at H
    simpa only [Function.onFun,Finset.image_insert,Finset.image_singleton,Finset.insert_union,Finset.singleton_union] using H
  have HmaxZ : familyContractionRank B (supportCovector {leaf p₃,leaf q₃})≤
      familyContractionRank B (supportCovector {leaf p,leaf q}) := by
    have H := hEmax Z hZM
    simpa only [score,EE,ZZ,Finset.image_insert,Finset.image_singleton] using H
  have hDis' : Disjoint ({p,q,leaf p,leaf q}:Finset (Fin n)) {p',q',leaf p',leaf q'} := by
    have H := hDis hE hDM Dne.symm
    rw [EE,DD] at H
    simpa only [Function.onFun,Finset.image_insert,Finset.image_singleton,Finset.insert_union,Finset.singleton_union] using H
  have Hmax : familyContractionRank B (supportCovector {leaf p',leaf q'})≤
      familyContractionRank B (supportCovector {leaf p,leaf q}) := by
    have H := hEmax D hDM
    simpa only [score,EE,DD,Finset.image_insert,Finset.image_singleton] using H
  refine ⟨B,hBF,hB,hBI,p,q,leaf p,leaf q,p',q',leaf p',leaf q',p₃,q₃,leaf p₃,leaf q₃,
    ef,es,et,HdisEZ,HdisDZ,(leaf_spec p hp).1,(leaf_spec q hq).1,(leaf_spec p' hp').1,
    (leaf_spec q' hq').1,(leaf_spec p₃ hp₃).1,(leaf_spec q₃ hq₃).1,hDis',
    (leaf_spec p hp).2,(leaf_spec q hq).2,(leaf_spec p' hp').2,(leaf_spec q' hq').2,?_,?_⟩
  · exact tree_large_counterexample_initial_pair_cap hG r22 hm hReplay root hB hBI badB hpq (leaf_spec p hp).1
      (leaf_spec q hq).1 (leaf_spec p hp).2 (leaf_spec q hq).2
      (fun u hx hy => by simp [supportCovector,hx,hy])
  · intro C hC
    exact ⟨Hmax.trans (support_covector_rank_mono B hC),HmaxZ.trans (support_covector_rank_mono B hC)⟩

#print axioms protected_triple_start

end HTTrees.Exterior
