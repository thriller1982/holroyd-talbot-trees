module

public import HTTrees.TreeJ7OrdinaryPath
public import HTTrees.TreeJ7StartRank

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

/-- In the first ordering the initial second covector agrees in support
with the first, so unconstrained nonzero coefficients do not affect
the .8 initial estimate. -/
theorem tree_j7_ordinary_endpoint {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    {p q x y p' q' x' y' : Fin n}
    (e : SupportEdge G Finset.univ p q x y) (e' : SupportEdge G Finset.univ p' q' x' y')
    (dis : Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'})
    (C : Finset (Fin n)) (hC : ({x,y,x',y'}:Finset (Fin n))⊆C)
    (b : Fin n→ℚ) (hb : ∀ z∈C, b z≠0)
    (i : Fin 6) (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let α : Fin n→ℚ := supportCovector C
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let row := j4[i.val]?.getD (0,0,0,0)
    let P := c1P G r
    let a := c1T G r
    minor α b x x'≠0 → minor α b y x'≠0 → minor α b x y'≠0 → minor α b y y'≠0 →
    (familyContractionRank F α:ℚ)≤(489/1000)*P →
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    (Module.finrank ℚ (S.map (contraction b)):ℚ)/P<((row.2.2.1:ℚ)/1000)*a := by
  intro α S row P a mxx myx mxy myy hRank hL hU
  have hx : x∈C := hC (by simp)
  have hy : y∈C := hC (by simp)
  have hx' : x'∈C := hC (by simp)
  have hy' : y'∈C := hC (by simp)
  have ax : α x≠0 := by simp [α,supportCovector,hx]
  have ay : α y≠0 := by simp [α,supportCovector,hy]
  have H := tree_j7_second_start_rank hG r22 hm hReplay root hF hI hSM e e' dis α (restrictCovector C b)
    ax ay (by rwa [restrictCovector_minor α b hx hx']) (by rwa [restrictCovector_minor α b hy hx'])
    (by rwa [restrictCovector_minor α b hx hy']) (by rwa [restrictCovector_minor α b hy hy'])
    hRank (restrict_second_rank_le_of_support F C α b hb le_rfl)
  have ⟨_,a0,_,_,_,_,_,_⟩ := tree_large_counterexample_window hG r22 hm hReplay root hF hI hSM
  have aP : 0≤a := by change 0≤c1T G r; linarith only [a0]
  have ex := j7_available_exactness (Or.inl e) (Or.inl e') dis α (restrictCovector C b) ax ay
    (by rwa [restrictCovector_minor α b hx hx']) (by rwa [restrictCovector_minor α b hy hx'])
    (by rwa [restrictCovector_minor α b hx hy']) (by rwa [restrictCovector_minor α b hy hy'])
  have start := tree_j5_initial_below hG r22 hm hReplay root hF hI hSM α (restrictCovector C b)
    ex.2.1 ex.2.2 i aP hL hU H
  exact tree_j7_ordinary_path_from_below hG r22 hm hReplay root hF hI hSM e e' dis α b
    ax ay mxx myx mxy myy C hC i T hT hL hU start

#print axioms tree_j7_ordinary_endpoint

end HTTrees.Exterior
