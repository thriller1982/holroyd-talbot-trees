module

public import HTTrees.TreeJ7ProtectedExactness
public import HTTrees.TreeJ7Counterexample

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover PowerSeries
open scoped PowerSeries BigOperators

/-- At an ordinary step, the two full protected pairs give every
ambient and moment hypothesis needed by the J7 exclusion. -/
theorem tree_j7_ordinary_no_jump {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    {p q x y p' q' x' y' : Fin n}
    (e : SupportEdge G Finset.univ p q x y) (e' : SupportEdge G Finset.univ p' q' x' y')
    (dis : Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'})
    (vx : v≠x) (vy : v≠y) (vx' : v≠x') (vy' : v≠y')
    (α β β' : Fin n→ℚ) (ax : α x≠0) (ay : α y≠0)
    (mxx : minor α β x x'≠0) (myx : minor α β y x'≠0)
    (mxy : minor α β x y'≠0) (myy : minor α β y y'≠0)
    (hb : ∀ u∈({x,y,x',y'}:Finset (Fin n)), β' u=β u)
    (hEq : ∀ w, coordinate ℚ v w=0 → contraction β' w=contraction β w)
    (i : Fin 6) (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let P := c1P G r
    let a := c1T G r
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let row := j4[i.val]?.getD (0,0,0,0)
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    (Module.finrank ℚ (S.map (contraction β)):ℚ)/P≤((row.2.2.1:ℚ)/1000)*a →
    ((row.2.2.2:ℚ)/1000)*a≤(Module.finrank ℚ (S.map (contraction β')):ℚ)/P → False := by
  intro P a S row hL hU hOld hNew
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset (Fin n)).erase v
  have Hm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  obtain ⟨hr,_,_,_,_,_,_,_⟩ := tree_large_counterexample_window hG r22 hm hReplay root hF hI hSM
  have PP : 0<P := c1P_pos hG.isAcyclic (by omega) Hm
  have Hrange : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have Hn : 4*r≤n := by simpa using IsTree_four_mul_le_card hG Hrange
  have hMJ : MinRankOn G J (2*r-1) := hm.outsideClosed (Finset.mem_univ v)
  have hMH : MinRankOn G H (2*r-1) := hm.erase v
  obtain ⟨eJ,eH⟩ := j7_ordinary_available_pairs e (Finset.mem_univ v) vx vy
  obtain ⟨fJ,fH⟩ := j7_ordinary_available_pairs e' (Finset.mem_univ v) vx' vy'
  obtain ⟨_,eaJ,ebJ⟩ := j7_available_exactness eJ fJ dis α β ax ay mxx myx mxy myy
  obtain ⟨_,eaH,ebH⟩ := j7_available_exactness eH fH dis α β ax ay mxx myx mxy myy
  have mb {u w : Fin n} (hu : u∈({x,y,x',y'}:Finset (Fin n))) (hw : w∈({x,y,x',y'}:Finset (Fin n)))
      (h : minor α β u w≠0) : minor α β' u w≠0 := by
    change α u*β' w-α w*β' u≠0
    rwa [hb w hw,hb u hu]
  obtain ⟨ea₀,ea,eb⟩ := j7_available_exactness (Or.inl e) (Or.inl e') dis α β' ax ay
    (mb (by simp) (by simp) mxx) (mb (by simp) (by simp) myx)
    (mb (by simp) (by simp) mxy) (mb (by simp) (by simp) myy)
  obtain ⟨hdJ,normJ⟩ := j7_ordinary_image_ambient hG.isAcyclic (by omega) hMJ α β eaJ ebJ
  have hdH := ExteriorAmbient.forestBicycle_depth_of_exact hG.isAcyclic (by omega) hMH α β eaH ebH
  have hdC := ExteriorAmbient.forestBicycle_depth_of_exact hG.isAcyclic (by omega) hm α β' ea eb
  rw [show 2*r-1-2=2*r-3 by omega] at hdJ hdH
  have hdC' := ExteriorAmbient.depth_mono _ (by omega : 2*r-3≤2*r-2) hdC
  have JN := normJ (2*r-3)
  have HN := ExteriorAmbient.forestBicycle_normalization G H α β (2*r-3) eaH ebH
  have CN := ExteriorAmbient.forestBicycle_normalization G Finset.univ α β' (2*r-3) ea eb
  have E : ((2*r-3+2:ℕ):ℤ)=2*(r:ℤ)-1 := by omega
  rw [E] at JN HN CN
  have V (t : ℕ) (ht : t≤r-1) : 0≤coeff t (j2KernelSeries G Finset.univ v r 1-(0:ℚ⟦X⟧)) := by
    change 0≤coeff t (forestH G J (2*r-1:ℤ)-0)
    rw [sub_zero]
    exact coeffNN_forestH hG.isAcyclic (Hm.outsideClosed (Finset.mem_univ v)) t
  have VV := j7_group_atom_mixture hG.isAcyclic (Finset.mem_univ v) hr Hm PP 0 (by simp) V
  apply tree_j7_counterexample_no_jump hG r22 hm hReplay root v hF hI hSM α β β' hEq ea₀ i 0 T hT
    hdJ hdH hdC'
  · simpa only [dimensionNormalize_zero,sub_zero] using JN
  · simpa only [mul_zero,dimensionNormalize_zero,add_zero] using HN
  · exact CN
  · exact hL
  · exact hU
  · exact hOld
  · exact hNew
  · simp [dimensionNormalize_zero,phi]
  · simpa only [dimensionNormalize_zero,c1P] using VV

#print axioms tree_j7_ordinary_no_jump

end HTTrees.Exterior
