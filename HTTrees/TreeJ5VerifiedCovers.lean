module

public import HTTrees.TreeJ5Graph
public import HTTrees.CertJ5R1All
public import HTTrees.CertJ5R2All
public import HTTrees.CertJ5R3All

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

/-- All dyadic boxes of the first three J5 table rows are now certified. -/
theorem j5_verified_cover_first_three (i : Fin 3) :
    ∃ T : GridCover (Fin (.j5:System).ncut) Witness,
      T.valid (certificateCheck .j5 i.val atomColumns) (orderRequired .j5) (unitGrid .j5) := by
  fin_cases i
  · exact ⟨CertJ5R1.nRootT,CertJ5R1.verified⟩
  · exact ⟨CertJ5R2.nRootT,CertJ5R2.verified⟩
  · exact ⟨CertJ5R3.nRootT,CertJ5R3.verified⟩

#print axioms j5_verified_cover_first_three

end HTTrees.Section8

namespace HTTrees.Exterior

open ForestAnalytic ExactCover Section8

/-- The first three second-covector bands are fully excluded. -/
theorem tree_j5_first_three_bands_excluded {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hr : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) (α γ : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
      (forestSpan G Finset.univ))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (γ x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
        (forestSpan G Finset.univ))) (i : Fin 3) :
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let T := (j4[i.val]?.getD (0,0,0,0))
    let P := c1P G r
    let x := (Module.finrank ℚ (S.map (contraction γ)):ℚ)/P
    let y := (Module.finrank ℚ (CycleSpace (contraction γ) S):ℚ)/P
    (T.1:ℚ)/1000≤x+y → x+y≤(T.2.1:ℚ)/1000 →
    ((T.2.2.1:ℚ)/1000)*c1T G r≤x → x≤((T.2.2.2:ℚ)/1000)*c1T G r → False := by
  intro S T P x y L U L' U'
  obtain ⟨Cover,hC⟩ := j5_verified_cover_first_three i
  exact tree_j5_band_excluded_of_cover hG hr hm hReplay v hF hI hSM α γ exa exb
    (i.castLE (by decide)) Cover hC L U L' U'

#print axioms tree_j5_first_three_bands_excluded

end HTTrees.Exterior
