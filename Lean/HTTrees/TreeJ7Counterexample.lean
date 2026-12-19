module

public import HTTrees.TreeJ7GraphJump
public import HTTrees.TreeJ7Error
public import HTTrees.TreeJ2JumpGraph

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover PowerSeries
open scoped PowerSeries BigOperators

/-- Apply the graph jump exclusion to a large tree counterexample.
Only ambient exactness/depth and the corrected positive mixture are
branch-specific; the degree bound, total mass, cubic moment, and
two central errors are supplied here. -/
theorem tree_j7_counterexample_no_jump {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    (α β β' : Fin n→ℚ)
    (hEq : ∀ w, coordinate ℚ v w=0 → contraction β' w=contraction β w)
    (ex : ExactOn (contraction α) (forestSpan G Finset.univ)) (i : Fin 6)
    (Q : ℤ⟦X⟧) (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let P := c1P G r
    let a := c1T G r
    let R := dimensionNormalize (2*r-1) Q
    let Y := j7Measure G Finset.univ v r R 1 1/P
    let U := faceSpan (K:=ℚ) F
    let S := U.map (contraction α)
    let A := (ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) α).kernelAgain β
    let B := (ExteriorAmbient.forestKernel G (Finset.univ.erase v) α).kernelAgain β
    let C := (ExteriorAmbient.forestKernel G Finset.univ α).kernelAgain β'
    let row := j4[i.val]?.getD (0,0,0,0)
    A.HasDepth (2*r-3) → B.HasDepth (2*r-3) → C.HasDepth (2*r-3) →
    A.normalization (2*r-3)=forestH G (outsideClosed G Finset.univ v) (2*r-1:ℤ)-R →
    B.normalization (2*r-3)=forestH G (Finset.univ.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q) →
    C.normalization (2*r-3)=forestH G Finset.univ (2*r-1:ℤ) →
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    (Module.finrank ℚ (S.map (contraction β)):ℚ)/P≤((row.2.2.1:ℚ)/1000)*a →
    ((row.2.2.2:ℚ)/1000)*a≤(Module.finrank ℚ (S.map (contraction β')):ℚ)/P →
    0≤phi (r-1) (2*r-1) R →
    (∃ m : Fin 2 × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=j7Measure G Finset.univ v r R j (X^h.val)/P) ∧
      (∑ a : Fin 2 × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1)) →
    False := by
  intro P a R Y U S A B C row hA hB hC nA nB nC hL hH hOld hNew hPhi hAtoms
  have Hm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  obtain ⟨hr,a0,a1,_,q1,q2,_,N⟩ :=
    tree_large_counterexample_window hG r22 hm hReplay root hF hI hSM
  have PP : 0<P := c1P_pos hG.isAcyclic (by omega) Hm
  have Hrange : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have Hn : 4*r≤n := by simpa using IsTree_four_mul_le_card hG Hrange
  have Hlar := forest_laurent_bound_five hG.isAcyclic hm (by omega) PP.le
    (by linarith only [N,show (0:ℚ)≤r by positivity])
  have HF : ∀ s∈F, s∈degreeFaces G Finset.univ r := fun s hs =>
    mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hF s hs).2,(hF s hs).1⟩
  have Hdeg := tree_large_counterexample_degree_cap hG r22 hm hReplay root hF hI hSM v
  rw [← coordinate_rank_faceSpan (L:=ℚ) F v,← familyContractionRank_singleton] at Hdeg
  have YQ : Y≤c1Q G r := by
    change j7Measure G Finset.univ v r R 1 1/P≤_
    simp only [j7Measure,show (1:Fin 2)≠0 by decide,ite_false,one_mul]
    rw [j2Measure_one G Finset.univ v (show 0<r by omega)]
    exact (div_le_div_of_nonneg_right (sub_le_self _ hPhi) PP.le).trans (c1Sigma_le_Q (by omega) PP v)
  have Mass : max (templateQ0 a+(53/100)/(r:ℚ)) Y≤(Module.finrank ℚ U:ℚ)/P := by
    letI : Module.Finite ℚ U := Module.Finite.of_basis (faceSpanBasis F)
    have E : Module.finrank ℚ U=F.card := by
      exact (Module.finrank_eq_card_basis (faceSpanBasis F)).trans (Fintype.card_coe F)
    rw [E]
    exact (max_le q1 YQ).trans (div_le_div_of_nonneg_right hSM.le PP.le)
  have CB : coeff 0 (B.normalization (r+(r-3)))≤1 := by
    rw [show r+(r-3)=2*r-3 by omega,nB,← show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega,
      ← dimensionNormalize_forestH,← dimensionNormalize_add,
      j7_normalized_deletion_constant G _ _ Q (by omega)]
  have CC : coeff 0 (C.normalization (r-2+(r-1)))≤1 := by
    rw [show r-2+(r-1)=2*r-3 by omega,nC,← show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega,
      forestH_coeff_zero_nat]
  have eB := j7_error_of_constant_le_one hG.isAcyclic hr Hm Hn B (by omega) CB
  have eC := j7_error_of_constant_le_one hG.isAcyclic hr Hm Hn C (by omega) CC
  have cubic := forest_third_moment_upper hG.isAcyclic (by omega) Hm (by simpa using Hn)
  have a2 : momentL G Finset.univ r (X^3)/P≤(38766/100000)*a := by
    simpa only [a,P,c1T,c1P,← pow_two,mul_div_assoc] using div_le_div_of_nonneg_right cubic PP.le
  have hUF : U≤degreeSpace G Finset.univ r := by
    apply Submodule.span_mono
    rintro z ⟨s,hs,rfl⟩
    exact ⟨s,HF s hs,rfl⟩
  have Hdg : (Module.finrank ℚ (U.map (coordinate ℚ v)):ℚ)/P≤41/100 := by
    apply (div_le_iff₀ PP).mpr
    change (Module.finrank ℚ ((faceSpan F).map (coordinate ℚ v)):ℚ)≤_
    rwa [← familyContractionRank_singleton]
  exact j7_graph_jump_excluded hr (by omega) G Finset.univ (Finset.mem_univ v)
    α β β' hUF (faceSpan_wedgeZero_of_intersecting F (by omega) (fun s hs=>(hF s hs).1) hI)
    hEq ex PP Hlar i Q a Y (by simp only [a,c1T,c1P,pow_two]) a0.le a1 a2 (YQ.trans q2.le) T hT
    hA hB hC nA nB nC eB eC hL hH hOld hNew Hdg Mass rfl hAtoms

#print axioms tree_j7_counterexample_no_jump

end HTTrees.Exterior
