module

public import HTTrees.TreeJ5AllCovers

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover Section8

/-- With the J4 interval already selected for the first image, a second
covector of normalized rank at most .8 lies strictly below the
interval's lower second-rank bound. -/
theorem tree_j5_initial_below {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hr : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) (α γ : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
      (forestSpan G Finset.univ))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (γ x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
        (forestSpan G Finset.univ))) (i : Fin 6)
    (ha : 0≤c1T G r) :
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let T := j4[i.val]?.getD (0,0,0,0)
    let P := c1P G r
    let x := (Module.finrank ℚ (S.map (contraction γ)):ℚ)/P
    (T.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(T.2.1:ℚ)/1000 →
    x≤(8/10)*c1T G r → x<((T.2.2.1:ℚ)/1000)*c1T G r := by
  intro S T P x hL hU hX
  letI : Module.Finite ℚ (E ℚ (Fin n)) := Module.Finite.of_basis faceBasis
  let y := (Module.finrank ℚ (CycleSpace (contraction γ) S):ℚ)/P
  have E : x+y=(Module.finrank ℚ S:ℚ)/P := by
    change _ / P + _ / P = _
    rw [← add_div]
    congr 1
    exact_mod_cast (dimension_split (contraction γ) S).symm
  by_contra! h
  have U : x≤((T.2.2.2:ℚ)/1000)*c1T G r :=
    hX.trans (mul_le_mul_of_nonneg_right (j4_upper_gt_start i).le ha)
  exact tree_j5_bands_excluded hG hr hm hReplay v hF hI hSM α γ exa exb i
    (E.symm ▸ hL) (E.symm ▸ hU) h U

#print axioms tree_j5_initial_below

end HTTrees.Exterior
