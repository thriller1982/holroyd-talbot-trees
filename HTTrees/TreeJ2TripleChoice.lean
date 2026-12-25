module

public import HTTrees.TreeJ2PrefixChoice
public import HTTrees.TreeProtectedTriple

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

/-- The first band is attained for a compressed counterexample, with
a maximal protected start and another disjoint pair available.
J2's numerical cover is its sole remaining section-specific input. -/
theorem tree_choose_first_covector_triple {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2):ℚ)<F.card)
    (T : GridCover (Fin (.j2 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j2 0 atomColumns) (orderRequired .j2) (unitGrid .j2)) :
    ∃ B, B.card=F.card ∧ UniformIndependent G (k+2) B ∧ Intersecting B ∧
      ∃ (p q x y p' q' x' y' p₃ q₃ x₃ y₃ : Fin n),
        SupportEdge G Finset.univ p q x y ∧
        SupportEdge G Finset.univ p' q' x' y' ∧ SupportEdge G Finset.univ p₃ q₃ x₃ y₃ ∧
        Disjoint ({p,q,x,y}:Finset (Fin n)) {p₃,q₃,x₃,y₃} ∧
        Disjoint ({p',q',x',y'}:Finset (Fin n)) {p₃,q₃,x₃,y₃} ∧
        LeafAt G x p ∧ LeafAt G y q ∧ LeafAt G x' p' ∧ LeafAt G y' q' ∧
        LeafAt G x₃ p₃ ∧ LeafAt G y₃ q₃ ∧
        Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'} ∧
        LeafStable B p x ∧ LeafStable B q y ∧ LeafStable B p' x' ∧ LeafStable B q' y' ∧
        ∃ C : Finset (Fin n), ({x,y}:Finset (Fin n))⊆C ∧
          (({x',y'}:Finset (Fin n))⊆C ∨ C⊆{x,y,x'}) ∧
          (43/100)*c1P G (k+2)≤(familyContractionRank B (supportCovector C):ℚ) ∧
          (familyContractionRank B (supportCovector C):ℚ)≤(489/1000)*c1P G (k+2) ∧
          familyContractionRank B (supportCovector {x',y'})≤familyContractionRank B (supportCovector C) ∧
          familyContractionRank B (supportCovector {x₃,y₃})≤familyContractionRank B (supportCovector C) := by
  have Hm : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have Hr : InRange G (k+2) := ⟨by omega,fun A hA=>Hm A (maximalIn_univ_iff.mpr hA)⟩
  have Hn := IsTree_four_mul_le_card hG Hr
  obtain ⟨B,hBF,hB,hBI,p,q,x,y,p',q',x',y',p₃,q₃,x₃,y₃,e,e',e₃,dis13,dis23,lx,ly,lx',ly',lx₃,ly₃,d,sx,sy,sx',sy',hStart,hMax⟩ :=
    protected_triple_start hG (by omega) Hm hReplay root hF hI hSM
  have hSMB : (maxStar G (k+2):ℚ)<B.card := by rwa [hBF]
  obtain ⟨_,_,_,q0,q1,_,_,_⟩ :=
    tree_large_counterexample_window hG (by omega) Hm hReplay root hB hBI hSMB
  have Adm : IsAdmissible G Finset.univ (2*((k+2:ℕ):ℤ)) := by
    change MinRankOn G Finset.univ (2*((k+2:ℕ):ℤ)).toNat
    simpa only [show (2*((k+2:ℕ):ℤ)).toNat=2*k+4 by omega] using hm
  have PP := c1P_pos hG.isAcyclic (by omega : 0<k+2) Adm
  have hc : (774/1000)*c1P G (k+2)<(B.card:ℚ) :=
    ((lt_div_iff₀ PP).mp (q0.trans_le q1)).trans hSMB
  have HE := tree_full_support_rank_gt_43 hG.isAcyclic (show 62≤k+2 by omega) Hm (by simpa using Hn) hB hBI hc
  obtain ⟨C,hC,caseC,hL,hU⟩ := protected_first_path_prefix
    hG hk hm hReplay root hB hBI hSMB e sx sy x' y' hStart HE.le T hT
  exact ⟨B,hBF,hB,hBI,p,q,x,y,p',q',x',y',p₃,q₃,x₃,y₃,e,e',e₃,dis13,dis23,lx,ly,lx',ly',lx₃,ly₃,d,sx,sy,sx',sy',C,hC,caseC,hL,hU,hMax C hC⟩

#print axioms tree_choose_first_covector_triple

end HTTrees.Exterior
