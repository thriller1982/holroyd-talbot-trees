module

public import HTTrees.ExteriorAtomicIndependentReduction
public import HTTrees.ExteriorAtomicPostorderReduction
public import HTTrees.ExteriorTransitionVanishing
public import HTTrees.ExteriorAtomicError
public import HTTrees.ExteriorOrderedBranchAmbient
public import HTTrees.ExteriorTransitionFirstLarge
public import HTTrees.TreeTransitionOrder
public import HTTrees.TreeLeafCompression
public import HTTrees.ExteriorLeafShear
public import HTTrees.ExteriorGenericFamilyHead

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n

noncomputable def standardTransitionError (k : ℕ) : ℚ := ((2*k+2).choose (k+1) : ℕ)

def TreeTransitionConsequence (G : SimpleGraph Vₙ) (k : ℕ) (M S e : ℚ) : Prop :=
  M    ≤    momentL G Finset.univ (k+2) momentF+2*e ∨
    ∃ (d : ℕ) (v : Vₙ), 1    ≤    d ∧ d    ≤    k ∧
      S-2*e/((k : ℚ)/n) <
        momentL G Finset.univ (k+2) ((1-momentX^d)*momentF)+
          momentL G (outsideClosed G Finset.univ v) (k+1) (momentX^d)

theorem supportCovector_lift (C : Finset Vₙ) :
    (fun x => algebraMap ℚ (CovectorField Vₙ) (supportCovector (L:=ℚ) C x)) =
      supportCovector (L:=CovectorField Vₙ) C := by
  funext x
  by_cases hx : x∈C <;> simp [supportCovector,hx]

theorem independent_first_large_tree {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 0 < k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    {C : Finset Vₙ} {v : Vₙ}
    (hC : Independent G C) (hCv : C⊆outsideClosed G Finset.univ v)
    (hSM : (maxStar G (k+2) : ℚ) < F.card)
    (hSingle : (familyContractionRank F (supportCovector {v}) : ℚ)    ≤   
      forestThreshold G Finset.univ {v} (k+1))
    (hBefore : (familyContractionRank F (supportCovector C) : ℚ)    ≤   
      forestThreshold G Finset.univ C (k+1)+standardTransitionError k)
    (hAfter : forestThreshold G Finset.univ (insert v C) (k+1)+standardTransitionError k <
      (familyContractionRank F (supportCovector (insert v C)) : ℚ)) :
    TreeTransitionConsequence G k F.card (maxStar G (k+2)) (standardTransitionError k) := by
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
  have R := independent_support_transition_reduction hk hF' hI hG.isAcyclic (v:=v) (Finset.mem_univ v) a hn
    l hl hH hJ hCv hC ha han hm hb hA hB hD hS hdep (e:=standardTransitionError k)
    (by unfold standardTransitionError; positivity)
    (ExteriorAmbient.cutError_le_central _ (by omega))
    (ExteriorAmbient.cutError_le_central _ (by omega))
    (ExteriorAmbient.cutError_le_central _ (by omega))
    (link_coeff_le_maxStar G Finset.univ v (k+1)) hSM
  have hvC : v∉C := fun h => (mem_outsideClosed.mp (hCv h)).2.1 rfl
  have E := supportCovector_insert (L:=ℚ) hvC
  dsimp only at R
  have hBefore' : (familyContractionRank F a : ℚ)    ≤   
      numeratorAtomicMass (ratSeries (imageSeries G Finset.univ
        (fun x => algebraMap ℚ (CovectorField Vₙ) (a x)))) (k+1) (k+1) (2/3)+standardTransitionError k := by
    change _    ≤    numeratorAtomicMass (ratSeries (imageSeries G Finset.univ
      (fun x => algebraMap ℚ (CovectorField Vₙ) (supportCovector C x)))) _ _ _ + _
    rw [supportCovector_lift]
    exact hBefore
  rw [forestThreshold,E] at hAfter
  have hAfter' : numeratorAtomicMass (ratSeries (imageSeries G Finset.univ
      (fun x => algebraMap ℚ (CovectorField Vₙ) (a x+if x=v then 1 else 0)))) (k+1) (k+1) (2/3)+
      standardTransitionError k < (familyContractionRank F (fun x => a x+if x=v then 1 else 0) : ℚ) := by
    have EL : (fun x => algebraMap ℚ (CovectorField Vₙ) (a x+if x=v then 1 else 0)) =
        supportCovector (L:=CovectorField Vₙ) (insert v C) := by
      exact (congrArg (fun c : Vₙ → ℚ => fun x => algebraMap ℚ (CovectorField Vₙ) (c x)) E.symm).trans
        (supportCovector_lift (insert v C))
    rw [EL]
    exact hAfter
  rcases R hSingle hBefore' hAfter' with h|⟨d,h0,h1,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,v,h0,h1,h⟩

set_option maxHeartbeats 850000 in
theorem tree_first_large_cases {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 0 < k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2) : ℚ) < F.card) :
    TreeTransitionConsequence G k F.card (maxStar G (k+2)) (standardTransitionError k) ∨
    ∃ T : Finset (Finset Vₙ), T.card=F.card ∧ UniformIndependent G (k+2) T ∧ Intersecting T ∧
      ((∃ v : Vₙ, forestThreshold G Finset.univ {v} (k+1) <
        (familyContractionRank T (supportCovector {v}) : ℚ)) ∨
       ∃ (root : Vₙ) (L C : Finset Vₙ) (v : Vₙ), MaximalIndependent G L ∧ L⊆C ∧ v∉C ∧
         (∀ x∉L, ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z) ∧
         (∀ x,G.Adj v x → ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z) ∧
         (∀ x∈C,x∉L → ∀ y,G.dist root x < G.dist root y → y∈C) ∧
         (∀ u, (familyContractionRank T (supportCovector {u}) : ℚ)  ≤  forestThreshold G Finset.univ {u} (k+1)) ∧
         (familyContractionRank T (supportCovector C) : ℚ)  ≤  forestThreshold G Finset.univ C (k+1)+standardTransitionError k ∧
         forestThreshold G Finset.univ (insert v C) (k+1)+standardTransitionError k <
           (familyContractionRank T (supportCovector (insert v C)) : ℚ)) := by
  classical
  have HN : 2*k+4  ≤  n := hm.le_domain_card.trans (by simp)
  have he : 0  ≤  standardTransitionError k := by unfold standardTransitionError; positivity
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
      (standardTransitionError k) he (fun v _ => Hsingle v) with hNo|⟨i,hi,_,hnew,_,_,hBefore,hAfter⟩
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
      exact Or.inl (Or.inl (E.trans (add_le_add le_rfl (by linarith only [he]))))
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
        have E := independent_first_large_tree hG hk hm hTF hTI hCI hCv hSMT (hSingle v) hBefore hAfter
        rw [hT] at E
        exact Or.inl E
      · have hvSupport : v∉supportVertices G := by
          intro hv
          obtain ⟨y,hy,hStable⟩ := hStable v hv
          have hyC := hLC (hLL (mem_lowDegreeSet.mpr (leafAt_lowDegree hy)))
          have E := leaf_add_support_not_first_large (Finset.mem_univ y) hyC hnew hy.2 hStable
            (k+1) (standardTransitionError k) hBefore
          exact (not_lt_of_ge E) hAfter
        have hvDeg (x : Vₙ) (hx : G.Adj v x) : ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z := by
          by_contra H
          exact hvSupport (mem_supportVertices.mpr ⟨x,hx.symm,fun y hy => by
            by_contra he
            exact H ⟨y,v,he,hy,hx.symm⟩⟩)
        exact Or.inr ⟨T,hT,hTF,hTI,Or.inr
          ⟨root,L,C,v,hLI,hLC,hnew,hCsub,hvDeg,hpost,hSingle,hBefore,hAfter⟩⟩
  · push Not at hSingle
    exact Or.inr ⟨T,hT,hTF,hTI,Or.inl hSingle⟩

theorem branch_domain_has_erased_prefix {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D A : Finset V) (l : List V) {E : Finset V}
    (hE : E∈branchDeletingDomains G (D \ A) l) :
    ∃ u∈l, ∃ P : Finset V, P⊆l.toFinset ∧ E=outsideClosed G D u \ (A∪P) := by
  induction l generalizing A with
  | nil => simp [branchDeletingDomains] at hE
  | cons u l ih =>
    rw [branchDeletingDomains,List.mem_cons] at hE
    rcases hE with rfl|hE
    · refine ⟨u,List.mem_cons_self,∅,Finset.empty_subset _,?_⟩
      ext x
      simp only [mem_outsideClosed,Finset.mem_sdiff,Finset.union_empty]
      tauto
    · have HE : (D \ A).erase u=D \ insert u A := by
        ext x
        simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert]
        tauto
      rw [HE] at hE
      obtain ⟨w,hw,P,hP,hE⟩ := ih (insert u A) hE
      refine ⟨w,List.mem_cons_of_mem _ hw,insert u P,?_ ,?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert u hP
      · simpa only [Finset.insert_union,Finset.union_insert] using hE

theorem ordered_branch_domain_under_anchor {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)]
    {E : Finset V} (hE : E∈branchDeletingDomains G (Finset.univ.erase v) (branchOrderedNeighbors hG v)) :
    ∃ u, G.Adj v u ∧ ∃ P : Finset V, (∀ x∈P,G.Adj v x) ∧ E=outsideClosed G Finset.univ u \ P := by
  have E₀ : (Finset.univ : Finset V).erase v=Finset.univ \ {v} := by
    ext x; simp [Finset.mem_sdiff]
  rw [E₀] at hE
  obtain ⟨u,hu,P,hP,E⟩ := branch_domain_has_erased_prefix Finset.univ {v} (branchOrderedNeighbors hG v) hE
  have hadj := (mem_branchOrderedNeighbors_iff hG v).mp hu
  refine ⟨u,hadj,P,fun x hx => (mem_branchOrderedNeighbors_iff hG v).mp (List.mem_toFinset.mp (hP hx)),?_⟩
  rw [E]
  ext x
  by_cases hx : x=v
  · subst x
    have H : v∉outsideClosed G Finset.univ u := fun h => (mem_outsideClosed.mp h).2.2 hadj.symm
    simp [Finset.mem_sdiff,H]
  · simp [Finset.mem_sdiff,hx]

set_option maxHeartbeats 850000 in
theorem postorder_first_large_tree {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 0 < k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    {root : Vₙ} {L C : Finset Vₙ} {v : Vₙ} (hL : MaximalIndependent G L)
    (hLC : L⊆C) (hvC : v∉C)
    (hdegree : ∀ x∉L, ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z)
    (hvDeg : ∀ x,G.Adj v x → ∃ y z,y≠z ∧ G.Adj x y ∧ G.Adj x z)
    (hpost : ∀ x∈C,x∉L → ∀ y,G.dist root x < G.dist root y → y∈C)
    (hSM : (maxStar G (k+2) : ℚ) < F.card)
    (hSingle : (familyContractionRank F (supportCovector {v}) : ℚ) ≤ forestThreshold G Finset.univ {v} (k+1))
    (hBefore : (familyContractionRank F (supportCovector C) : ℚ) ≤ 
      forestThreshold G Finset.univ C (k+1)+standardTransitionError k)
    (hAfter : forestThreshold G Finset.univ (insert v C) (k+1)+standardTransitionError k <
      (familyContractionRank F (supportCovector (insert v C)) : ℚ)) :
    TreeTransitionConsequence G k F.card (maxStar G (k+2)) (standardTransitionError k) := by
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
  have R := postorder_support_transition_reduction hk hF' hI hG.isAcyclic (v:=v) (Finset.mem_univ v)
    a (ha v hvC) hn l hl hH hJ hm hb hA hB hD hdep (hExQ.2.2.1 (k+1) (by omega))
    (e:=standardTransitionError k) (by unfold standardTransitionError; positivity)
    (ExteriorAmbient.cutError_le_central _ (by omega))
    (ExteriorAmbient.cutError_le_central _ (by omega))
    (ExteriorAmbient.cutError_le_central _ (by omega))
    (link_coeff_le_maxStar G Finset.univ v (k+1)) hSM
  dsimp only at R
  rw [EL,E'] at R
  have hEX (B : Finset Vₙ) (hBranch : B∈branchDeletingDomains G H l) (i : ℕ) (hi : i < k) :
      ExactAt (contraction aL) (degreeSpace G B i) (degreeSpace G B (i+1)) := by
    obtain ⟨u,hu,P,hP,rfl⟩ := ordered_branch_domain_under_anchor hG v hBranch
    exact hEx.2.2.2 hu hP i (by omega)
  rw [forestThreshold,familyContractionRank] at hBefore
  rw [forestThreshold,familyContractionRank,E] at hAfter
  rcases R (fun i hi => hEx.2.2.1 i (by omega)) (fun i hi => hEx.2.1 i (by omega)) hEX
    (fun i hi => hEx.1 i (by omega)) (fun i hi => hEx'.1 i (by omega)) hSingle hBefore hAfter with h|⟨d,h0,h1,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,v,h0,h1,h⟩

theorem tree_transition_unless_single_large {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {k : ℕ} (hk : 0 < k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset Vₙ)} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2) : ℚ) < F.card) :
    TreeTransitionConsequence G k F.card (maxStar G (k+2)) (standardTransitionError k) ∨
    ∃ (T : Finset (Finset Vₙ)) (v : Vₙ), T.card=F.card ∧ UniformIndependent G (k+2) T ∧ Intersecting T ∧
      forestThreshold G Finset.univ {v} (k+1) < (familyContractionRank T (supportCovector {v}) : ℚ) := by
  rcases tree_first_large_cases hG hk hm hF hI hSM with hh|⟨T,hT,hTF,hTI,hs|⟨root,L,C,v,
    hL,hLC,hvC,hdegree,hvDeg,hpost,hSingle,hBefore,hAfter⟩⟩
  · exact Or.inl hh
  · obtain ⟨v,hv⟩ := hs
    exact Or.inr ⟨T,v,hT,hTF,hTI,hv⟩
  · have hSM' : (maxStar G (k+2) : ℚ) < T.card := by rwa [hT]
    have H := postorder_first_large_tree hG hk hm hTF hTI (root:=root) hL hLC hvC
      hdegree hvDeg hpost hSM' (hSingle v) hBefore hAfter
    rw [hT] at H
    exact Or.inl H

#print axioms independent_first_large_tree
#print axioms tree_first_large_cases
#print axioms ordered_branch_domain_under_anchor
#print axioms postorder_first_large_tree
#print axioms tree_transition_unless_single_large

end HTTrees.Exterior
