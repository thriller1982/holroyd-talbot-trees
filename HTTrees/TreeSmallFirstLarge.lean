module

public import HTTrees.TreeSmallSupportReductions
public import HTTrees.TreeFirstLargeReduction
public import HTTrees.TreeSingleVertexNumerical

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n

set_option maxHeartbeats 1800000 in
theorem independent_first_large_small_false {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn' : 4*(k+2)≤n)
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    {C : Finset Vₙ} {v : Vₙ}
    (hC : Independent G C) (hCv : C⊆outsideClosed G Finset.univ v)
    (hSM : (maxStar G (k+2) : ℚ) < F.card)
    (hSingle : (familyContractionRank F (supportCovector {v}) : ℚ)    ≤   
      forestThreshold G Finset.univ {v} (k+1))
    (hBefore : (familyContractionRank F (supportCovector C) : ℚ)    ≤   
      forestThreshold G Finset.univ C (k+1)+smallNearError k)
    (hAfter : forestThreshold G Finset.univ (insert v C) (k+1)+smallNearError k <
      (familyContractionRank F (supportCovector (insert v C)) : ℚ)) :
    False := by
  classical
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset Vₙ).erase v
  let a := supportCovector (L:=ℚ) C
  let l := branchOrderedNeighbors hG v
  have ha (x : Vₙ) (hx : x∉C) : a x=0 := by simp [a,supportCovector,hx]
  have han (x : Vₙ) (hx : x∈C) : a x≠0 := by simp [a,supportCovector,hx]
  have haJ : ∀ x∉J, a x=0 := fun x hx => ha x (fun H => hx (hCv H))
  have hl : l.Nodup := branchOrderedNeighbors_nodup hG v
  have hH (u : Vₙ) (hu : u∈l) : u∈H :=
    Finset.mem_erase.mpr ⟨((mem_branchOrderedNeighbors_iff hG v).mp hu).ne.symm,Finset.mem_univ _⟩
  have hJ : H \ l.toFinset=J := erase_sdiff_branchOrderedNeighbors hG v
  obtain ⟨hn,hD,hI₀,hB,hA⟩ := transition_H_J_depth hG (Finset.mem_univ v) k hm a ha han (Or.inl hC)
  have hS := transition_independent_ambient_depth haJ hn hI₀ hB hA
  have hb (E : Finset Vₙ) (hE : E∈branchDeletingDomains G H l) : MinRankOn G E (2*k+3) :=
    branchOrderedDomains_minRank hG v hm hE
  have hdep (E : Finset Vₙ) (hE : E∈branchDeletingDomains G H l) :
      (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2) :=
    ordered_branch_ambient_depth hG v hm a ha han (Or.inl hC) true hE
  have hF' (s : Finset Vₙ) (hs : s∈F) : s∈degreeFaces G Finset.univ (k+2) :=
    mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hF s hs).2,(hF s hs).1⟩
  rw [familyContractionRank_singleton,forestThreshold_singleton (Finset.mem_univ v)] at hSingle
  have R := independent_support_small_excluded hk hk' hn' hF' hI hG (v:=v) (Finset.mem_univ v) a hn
    l hl hH hJ hCv hC ha han hReplay hm hb hA hB hD hS hdep hSM
  have hvC : v∉C := fun h => (mem_outsideClosed.mp (hCv h)).2.1 rfl
  have E := supportCovector_insert (L:=ℚ) hvC
  dsimp only at R
  have hBefore' : (familyContractionRank F a : ℚ)    ≤   
      numeratorAtomicMass (ratSeries (imageSeries G Finset.univ
        (fun x => algebraMap ℚ (CovectorField Vₙ) (a x)))) (k+1) (k+1) (2/3)+smallNearError k := by
    change _    ≤    numeratorAtomicMass (ratSeries (imageSeries G Finset.univ
      (fun x => algebraMap ℚ (CovectorField Vₙ) (supportCovector C x)))) _ _ _ + _
    rw [supportCovector_lift]
    exact hBefore
  rw [forestThreshold,E] at hAfter
  have hAfter' : numeratorAtomicMass (ratSeries (imageSeries G Finset.univ
      (fun x => algebraMap ℚ (CovectorField Vₙ) (a x+if x=v then 1 else 0)))) (k+1) (k+1) (2/3)+
      smallNearError k < (familyContractionRank F (fun x => a x+if x=v then 1 else 0) : ℚ) := by
    have EL : (fun x => algebraMap ℚ (CovectorField Vₙ) (a x+if x=v then 1 else 0)) =
        supportCovector (L:=CovectorField Vₙ) (insert v C) := by
      exact (congrArg (fun c : Vₙ → ℚ => fun x => algebraMap ℚ (CovectorField Vₙ) (c x)) E.symm).trans
        (supportCovector_lift (insert v C))
    rw [EL]
    exact hAfter
  exact R hSingle hBefore' hAfter'

set_option maxHeartbeats 1800000 in
theorem postorder_first_large_small_false {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn' : 4*(k+2)≤n)
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    {root : Vₙ} {L C : Finset Vₙ} {v : Vₙ} (hL : MaximalIndependent G L)
    (hLC : L⊆C) (hvC : v∉C)
    (hdegree : ∀ x∉L, ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z)
    (hvDeg : ∀ x,G.Adj v x → ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z)
    (hpost : ∀ x∈C,x∉L → ∀ y,G.dist root x < G.dist root y → y∈C)
    (hSM : (maxStar G (k+2) : ℚ) < F.card)
    (hSingle : (familyContractionRank F (supportCovector {v}) : ℚ) ≤ forestThreshold G Finset.univ {v} (k+1))
    (hBefore : (familyContractionRank F (supportCovector C) : ℚ) ≤ 
      forestThreshold G Finset.univ C (k+1)+smallNearError k)
    (hAfter : forestThreshold G Finset.univ (insert v C) (k+1)+smallNearError k <
      (familyContractionRank F (supportCovector (insert v C)) : ℚ)) :
    False := by
  classical
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset Vₙ).erase v
  let a := supportCovector (L:=ℚ) C
  let aL := supportCovector (L:=CovectorField Vₙ) C
  let a'L := supportCovector (L:=CovectorField Vₙ) (insert v C)
  let l := branchOrderedNeighbors hG v
  have ha (x : Vₙ) (hx : x∉C) : a x=0 := by simp [a,supportCovector,hx]
  have han (x : Vₙ) (hx : x∈C) : a x≠0 := by simp [a,supportCovector,hx]
  have hOrder : Independent G C ∨ ∃ (r : Vₙ) (S : Finset Vₙ), Independent G S ∧ S⊆C ∧
      ∀ x∈C,x∉S → ∀ y,G.dist r x < G.dist r y → y∈C := Or.inr ⟨root,L,hL.1,hLC,hpost⟩
  have hRange : InRange G (k+2) := by
    refine ⟨by omega,fun B hB => ?_⟩
    rw [show 2*(k+2)=2*k+4 by omega]
    exact hm B (maximalIn_univ_iff.mpr hB)
  have hvL : v∉L := fun h => hvC (hLC h)
  have hEx := exterior_transition_exactness hG hRange aL
    (hL:=hL) (hLa:=fun x hx => by simp [aL,supportCovector,hLC hx]) hdegree hvL hvDeg
  have hEx' := exterior_transition_exactness hG hRange a'L
    (hL:=hL) (hLa:=fun x hx => by simp [a'L,supportCovector,Finset.mem_insert_of_mem (hLC hx)]) hdegree hvL hvDeg
  have hExQ := exterior_transition_exactness hG hRange a
    (hL:=hL) (hLa:=fun x hx => han x (hLC hx)) hdegree hvL hvDeg
  obtain ⟨hn,hD,_,hB,hA⟩ := transition_H_J_depth hG (Finset.mem_univ v) k hm a ha han hOrder
  have hl : l.Nodup := branchOrderedNeighbors_nodup hG v
  have hH (u : Vₙ) (hu : u∈l) : u∈H :=
    Finset.mem_erase.mpr ⟨((mem_branchOrderedNeighbors_iff hG v).mp hu).ne.symm,Finset.mem_univ _⟩
  have hJ : H \ l.toFinset=J := erase_sdiff_branchOrderedNeighbors hG v
  have hb (E : Finset Vₙ) (hE : E∈branchDeletingDomains G H l) : MinRankOn G E (2*k+3) :=
    branchOrderedDomains_minRank hG v hm hE
  have hdep (E : Finset Vₙ) (hE : E∈branchDeletingDomains G H l) :
      (ExteriorAmbient.forestKernel G E a).HasDepth (2*k+2) :=
    ordered_branch_ambient_depth hG v hm a ha han hOrder false hE
  have hF' (s : Finset Vₙ) (hs : s∈F) : s∈degreeFaces G Finset.univ (k+2) :=
    mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hF s hs).2,(hF s hs).1⟩
  have E := supportCovector_insert (L:=ℚ) hvC
  have E' : (fun x => algebraMap ℚ (CovectorField Vₙ) (a x+if x=v then 1 else 0))=a'L :=
    (congrArg (fun c : Vₙ → ℚ => fun x => algebraMap ℚ (CovectorField Vₙ) (c x)) E.symm).trans
      (supportCovector_lift (insert v C))
  have EL : (fun x => algebraMap ℚ (CovectorField Vₙ) (a x))=aL := supportCovector_lift C
  rw [familyContractionRank_singleton,forestThreshold_singleton (Finset.mem_univ v)] at hSingle
  have R := postorder_support_small_excluded hk hk' hn' hF' hI hG (v:=v) (Finset.mem_univ v)
    a (ha v hvC) hn l hl hH hJ hReplay hm hb hA hB hD hdep (hExQ.2.2.1 (k+1) (by omega)) hSM
  dsimp only at R
  rw [EL,E'] at R
  have hEX (B : Finset Vₙ) (hBranch : B∈branchDeletingDomains G H l) (i : ℕ) (hi : i < k) :
      ExactAt (contraction aL) (degreeSpace G B i) (degreeSpace G B (i+1)) := by
    obtain ⟨u,hu,P,hP,rfl⟩ := ordered_branch_domain_under_anchor hG v hBranch
    exact hEx.2.2.2 hu hP i (by omega)
  rw [forestThreshold,familyContractionRank] at hBefore
  rw [forestThreshold,familyContractionRank,E] at hAfter
  exact R (fun i hi => hEx.2.2.1 i (by omega)) (fun i hi => hEx.2.1 i (by omega)) hEX
    (fun i hi => hEx.1 i (by omega)) (fun i hi => hEx'.1 i (by omega)) hSingle hBefore hAfter

set_option maxHeartbeats 1800000 in
theorem tree_small_first_large_only_single {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn' : 4*(k+2)≤n)
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2) : ℚ) < F.card) :
    ∃ (T : Finset (Finset Vₙ)) (v : Vₙ), T.card=F.card ∧ UniformIndependent G (k+2) T ∧ Intersecting T ∧
      forestThreshold G Finset.univ {v} (k+1) < (familyContractionRank T (supportCovector {v}) : ℚ) := by
  classical
  have HN : 2*k+4  ≤  n := hm.le_domain_card.trans (by simp)
  have he : 0  ≤  smallNearError k := by unfold smallNearError; positivity
  obtain ⟨T,hT,hTF,hTI,hStable⟩ :=
    tree_compress_all_leaf_supports hG.connected (by simpa using show 3  ≤  n by omega) hF hI
  have hSMT : (maxStar G (k+2) : ℚ)<T.card := by rwa [hT]
  by_cases hSingle : ∀ u : Vₙ, (familyContractionRank T (supportCovector {u}) : ℚ)  ≤  
      forestThreshold G Finset.univ {u} (k+1)
  · obtain ⟨L,hLI,hLL⟩ := exists_maximal_extending (lowDegreeSet_independent hG.connected (by
      simpa using show 3  ≤  n by omega))
    let root : Vₙ := ⟨0,by omega⟩
    let l := supportOrderList G root L
    obtain ⟨hld,hlu,_⟩ := supportOrderList_properties G root L
    have Hsingle (u : Vₙ) : (Module.finrank ℚ ↥((faceSpan T).map (coordinate ℚ u)) : ℚ)  ≤  
        momentL G (outsideClosed G Finset.univ u) (k+1) momentR₀ := by
      rw [← familyContractionRank_singleton,← forestThreshold_singleton (Finset.mem_univ u)]
      exact hSingle u
    rcases forest_first_large_or_no_large G Finset.univ T l hld hlu (k+1)
      (smallNearError k) he (fun v _ => Hsingle v) with hNo|⟨i,hi,_,hnew,_,_,hBefore,hAfter⟩
    · have H := hNo l.length le_rfl
      rw [List.take_length,hlu] at H
      have hrRange : InRange G (k+2) := by
        refine ⟨by omega,fun B hB => ?_⟩
        rw [show 2*(k+2)=2*k+4 by omega]
        exact hm B (maximalIn_univ_iff.mpr hB)
      have HN' := IsTree_four_mul_le_card hG hrRange
      have E := forest_no_large_generic (r:=k+2) (by omega) hG.isAcyclic
        hm (by simpa using HN') hTF hTI H
      rw [hT] at E
      have V : Vₙ := ⟨0,by omega⟩
      exact False.elim (tree_small_outer_template_excluded hG hk hk' hn' hm hReplay V hSM
        (E.trans (add_le_add le_rfl (by linarith only [he]))))
    · let C := (l.take i).toFinset
      let v := l[i]
      have hCsub (x : Vₙ) (hx : x∉L) : ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z := by
        by_contra hn
        exact hx (hLL (mem_lowDegreeSet.mpr hn))
      obtain ⟨hpost,hCases⟩ := supportOrderList_prefix G root L i hi
      rcases hCases with hIL|⟨hLC,hvL⟩
      · have hCI := hLI.1.mono (Finset.subset_insert _ _ |>.trans hIL)
        have hCv : C⊆outsideClosed G Finset.univ v := by
          intro x hx
          have hv : v∉C := hnew
          have hnx : x≠v := fun h => hv (h ▸ hx)
          refine mem_outsideClosed.mpr ⟨Finset.mem_univ _,hnx,?_⟩
          exact hLI.1 (hIL (Finset.mem_insert_self _ _)) (hIL (Finset.mem_insert_of_mem hx)) hnx.symm
        exact False.elim (independent_first_large_small_false hG hk hk' hn' hReplay hm hTF hTI
          hCI hCv hSMT (hSingle v) hBefore hAfter)
      · have hvSupport : v∉supportVertices G := by
          intro hv
          obtain ⟨y,hy,hStable⟩ := hStable v hv
          have hyC := hLC (hLL (mem_lowDegreeSet.mpr (leafAt_lowDegree hy)))
          have E := leaf_add_support_not_first_large (Finset.mem_univ y) hyC hnew hy.2 hStable
            (k+1) (smallNearError k) hBefore
          exact (not_lt_of_ge E) hAfter
        have hvDeg (x : Vₙ) (hx : G.Adj v x) : ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z := by
          by_contra H
          exact hvSupport (mem_supportVertices.mpr ⟨x,hx.symm,fun y hy => by
            by_contra he
            exact H ⟨y,v,he,hy,hx.symm⟩⟩)
        exact False.elim (postorder_first_large_small_false hG hk hk' hn' hReplay hm hTF hTI
          (root:=root) hLI hLC hnew hCsub hvDeg hpost hSMT (hSingle v) hBefore hAfter)
  · push Not at hSingle
    obtain ⟨v,hv⟩ := hSingle
    exact ⟨T,v,hT,hTF,hTI,hv⟩

theorem tree_small_rank_excluded {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true)
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F) :
    F.card≤maxStar G (k+2) := by
  by_contra! h
  have hSM : (maxStar G (k+2) : ℚ)<F.card := by exact_mod_cast h
  have hm' : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have range : InRange G (k+2) := ⟨by omega,fun B hB => hm' B (maximalIn_univ_iff.mpr hB)⟩
  have hn : 4*(k+2)≤n := by simpa only [Fintype.card_fin] using IsTree_four_mul_le_card hG range
  obtain ⟨T,v,hT,hTF,hTI,hLarge⟩ := tree_small_first_large_only_single hG hk hk' hn hReplay hm hF hI hSM
  have E : T⊆degreeFaces G Finset.univ (k+2) :=
    fun A hA => mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hTF A hA).2,(hTF A hA).1⟩
  obtain ⟨d,hd,hd',hTpl⟩ := forest_single_large_template hG.isAcyclic (v:=v) (by omega)
    hm' E hTI (by rwa [hT]) hLarge
  have H := tree_small_template_scaled_gap (r:=k+2) (d:=d) (mode:=1) hG (by omega) (by omega)
    hn hm' hReplay v hd (by omega) (by decide) (by omega) (by omega)
  have he : (0:ℚ)≤(transitionSmallError (k+2) 1 : ℚ) := by positivity
  have hf : (0:ℚ)≤(k+2-2 : ℕ)/((n : ℚ)-4) := by
    have HN : (4:ℚ)≤n := by exact_mod_cast (show 4≤n by omega)
    exact div_nonneg (by positivity) (by linarith)
  have N : (maxStar G (k+2) : ℚ)-forestTemplateNumerator G Finset.univ v (k+2) d≤0 := by linarith only [hTpl]
  rw [if_pos (show (1:ℕ)=1 from rfl)] at H
  exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg N hf).trans he)) H

#print axioms tree_small_rank_excluded

end HTTrees.Exterior
