module

public import HTTrees.TreeJ7OrdinaryJump
public import HTTrees.TreeJ7ExceptionalMixture
public import HTTrees.TreeJ7AmbientRestriction

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover PowerSeries
open scoped PowerSeries BigOperators

/-- At the single exceptional addition of a first protected leaf,
the third pair contracts both corrected local ambients. -/
theorem tree_j7_exceptional_no_jump {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    {p q v y p' q' x' y' : Fin n}
    (e : SupportEdge G Finset.univ p q v y) (e' : SupportEdge G Finset.univ p' q' x' y')
    (dis : Disjoint ({p,q,v,y}:Finset (Fin n)) {p',q',x',y'})
    (lv : LeafAt G v p) (ly : LeafAt G y q)
    {S₀ : Finset (Fin n)} (hS : S₀⊆outsideClosed G Finset.univ v) (hyS : y∈S₀)
    (hIS : Independent G S₀)
    (α β β' : Fin n→ℚ)
    (av : α v≠0) (ay : α y≠0)
    (aOff : ∀ x, x≠v → x∉S₀ → α x=0) (aOn : ∀ x∈S₀, α x≠0)
    (ap' : α p'=0) (ax' : α x'=0) (ay' : α y'=0)
    (bp' : β p'=0) (bx' : β x'≠0) (by' : β y'≠0)
    (bxEq : β' x'=β x') (byEq : β' y'=β y')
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
  -- In this branch the exceptional link removes v from the first support.
  let J := outsideClosed G Finset.univ v
  let L := CovectorField (Fin n)
  let cut : Fin n→ℚ := fun z=>if z=v then 0 else α z
  let a' : Fin n→L := fun x=>algebraMap ℚ L (cut x)
  let Q := homologySeries G J a'
  have Hm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  obtain ⟨hr,_,_,_,_,_,_,_⟩ := tree_large_counterexample_window hG r22 hm hReplay root hF hI hSM
  have PP : 0<P := c1P_pos hG.isAcyclic (by omega) Hm
  have Hrange : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have Hn : 4*r≤n := by simpa using IsTree_four_mul_le_card hG Hrange
  have ne {u w : Fin n} (hu : u∈({p,q,v,y}:Finset (Fin n))) (hw : w∈({p',q',x',y'}:Finset (Fin n))) :
      w≠u := fun h=>Finset.disjoint_left.mp dis hu (h ▸ hw)
  have mxx : minor α β' v x'≠0 := by simp [minor,bxEq,ax',av,bx']
  have myx : minor α β' y x'≠0 := by simp [minor,bxEq,ax',ay,bx']
  have mxy : minor α β' v y'≠0 := by simp [minor,byEq,ay',av,by']
  have myy : minor α β' y y'≠0 := by simp [minor,byEq,ay',ay,by']
  obtain ⟨ea₀,ea,eb⟩ := j7_available_exactness (Or.inl e) (Or.inl e') dis α β' av ay mxx myx mxy myy
  have hdC := ExteriorAmbient.forestBicycle_depth_of_exact hG.isAcyclic (by omega) hm α β' ea eb
  have hdC' := ExteriorAmbient.depth_mono _ (by omega : 2*r-3≤2*r-2) hdC
  have CN := ExteriorAmbient.forestBicycle_normalization G Finset.univ α β' (2*r-3) ea eb
  rw [show ((2*r-3+2:ℕ):ℤ)=2*(r:ℤ)-1 by omega] at CN
  have cutOff (z : Fin n) (hz : z∉S₀) : cut z=0 := by
    by_cases h : z=v
    · simp [cut,h]
    · simp [cut,h,aOff z h hz]
  have cutOn (z : Fin n) (hz : z∈S₀) : cut z≠0 := by
    have H := (mem_outsideClosed.mp (hS hz)).2.1
    simpa [cut,H] using aOn z hz
  have cz {z : Fin n} (h : α z=0) : cut z=0 := by simp [cut,h]
  have Hm' : MinRankOn G Finset.univ (2*(r-2)+4) := by
    rwa [show 2*(r-2)+4=2*r by omega]
  have kN : 2*(r-2)+3≤n := by omega
  have M := j7_exceptional_ambient hG kN Hm' lv ly e.adj e'
    (ne (by simp) (by simp)) (ne (by simp) (by simp))
    (ne (by simp) (by simp)) (ne (by simp) (by simp))
    hS hyS hIS cut β cutOff cutOn (cz ap') (cz ax') (cz ay') bp' bx' by'
  obtain ⟨DJ,DH,NJ,NH⟩ := M
  simp only [show 2*(r-2)+1=2*r-3 by omega,show 2*(r-2)+3=2*r-1 by omega] at DJ DH NJ NH
  have eqJ : ExteriorAmbient.forestImage G J α=ExteriorAmbient.forestImage G J cut :=
    (forestAmbient_eq_of_agree G J (fun z hz => by simp [cut,(mem_outsideClosed.mp hz).2.1])).1
  have eqH : ExteriorAmbient.forestKernel G (Finset.univ.erase v) α=
      ExteriorAmbient.forestKernel G (Finset.univ.erase v) cut :=
    (forestAmbient_eq_of_agree G _ (fun z hz => by simp [cut,(Finset.mem_erase.mp hz).1])).2
  change ((ExteriorAmbient.forestImage G J cut).kernelAgain β).HasDepth _ at DJ
  change ((ExteriorAmbient.forestImage G J cut).kernelAgain β).normalization _ =
    dimensionNormalize _ (independenceSeries G J X-Q) at NJ
  change ((ExteriorAmbient.forestKernel G (Finset.univ.erase v) cut).kernelAgain β).HasDepth _ at DH
  change ((ExteriorAmbient.forestKernel G (Finset.univ.erase v) cut).kernelAgain β).normalization _ =
    dimensionNormalize _ (independenceSeries G (Finset.univ.erase v) X+X*Q) at NH
  rw [← eqJ] at DJ NJ
  rw [← eqH] at DH NH
  rw [dimensionNormalize_sub,dimensionNormalize_forestH,
    show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega] at NJ
  rw [dimensionNormalize_add,dimensionNormalize_forestH,
    show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega] at NH
  have MJ : MinRankOn G J (2*r-1) := hm.outsideClosed (Finset.mem_univ v)
  have cutOff' (z : Fin n) (hz : z∉S₀) : a' z=0 := by simp [a',cutOff z hz]
  have cutOn' (z : Fin n) (hz : z∈S₀) : a' z≠0 := by simp [a',cutOn z hz]
  have hPhi : 0≤phi (r-1) (2*r-1) (dimensionNormalize (2*r-1) Q) := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact mul_nonneg (forestHomology_normalized_prefix_nonneg hG.isAcyclic (Finset.subset_univ J)
      MJ (by simpa using (show 2*r-1≤n by omega)) hIS a' cutOff'
      (fun z hz=>cutOn' z (Finset.mem_inter.mp hz).2) (by omega)) (by positivity)
  have VV := j7_exceptional_group_mixture hG.isAcyclic hr (by omega) Hm PP v S₀ hIS a' cutOff' cutOn'
    ((ExteriorAmbient.forestImage G J α).kernelAgain β) DJ
    (by rw [NJ,dimensionNormalize_sub,dimensionNormalize_forestH,
      show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega])
  exact tree_j7_counterexample_no_jump hG r22 hm hReplay root v hF hI hSM α β β' hEq ea₀ i Q T hT
    DJ DH hdC' NJ NH CN hL hU hOld hNew hPhi (by simpa only [c1P] using VV)

#print axioms tree_j7_exceptional_no_jump

end HTTrees.Exterior
