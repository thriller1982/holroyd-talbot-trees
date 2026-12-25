module

public import HTTrees.TreeSecondStartRank
public import HTTrees.TreeSecondStartDepth
public import HTTrees.TreeThirdMomentUpper
public import HTTrees.TreeLargeCounterexampleWindow
public import HTTrees.TreeSupportRankMono

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

/-- Synthesis of the two rank identities and the dyadic cut, assuming
the common second kernel has its predicted normalization and depth. -/
theorem second_start_cap_of_ambient {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} (hr : 62≤r) (hn : 2*r≤n) (hm : IsAdmissible G D (2*r:ℤ))
    {F : Finset (Finset (Fin n))} (a b : Fin n → ℚ)
    (K : ExteriorAmbient n) (norm : K.normalization (2*r-2)=forestH G D (2*r:ℤ))
    (depth : K.HasDepth (2*r-2))
    (hmean : momentL G D r (X^3)≤(40/100)*momentL G D r (X^2))
    (P0 : 0≤momentL G D r X)
    (p₂ : (362/1000)*momentL G D r X≤momentL G D r (X^2))
    (hd : (774/1000)*momentL G D r X≤(F.card:ℚ))
    (hx : (Module.finrank ℚ ((faceSpan F).map (contraction a)):ℚ)≤(49/100)*momentL G D r X)
    (hmax : Module.finrank ℚ ((faceSpan F).map (contraction b))≤
      Module.finrank ℚ ((faceSpan F).map (contraction a))) :
    let U := faceSpan (K:=ℚ) F
    let X₁ := (U.map (contraction a)).map (contraction b)
    let W₀ := CycleSpace (contraction b) (CycleSpace (contraction a) U)
    X₁≤K.rational.piece (r-2) → W₀≤K.rational.piece r → WedgeZero X₁ W₀ →
    (Module.finrank ℚ X₁:ℚ)≤(8/10)*momentL G D r (X^2) := by
  let U := faceSpan (K:=ℚ) F
  let S := U.map (contraction a)
  let Y := U.map (contraction b)
  let X₁ := S.map (contraction b)
  let W₀ := CycleSpace (contraction b) (CycleSpace (contraction a) U)
  change X₁≤K.rational.piece (r-2) → W₀≤K.rational.piece r → WedgeZero X₁ W₀ → _
  intro x1 w0 cw
  have I := second_start_image_rank F a b
  change Module.finrank ℚ X₁+F.card≤Module.finrank ℚ Y+Module.finrank ℚ S+Module.finrank ℚ W₀ at I
  have I' : (Module.finrank ℚ X₁:ℚ)+F.card≤(Module.finrank ℚ Y:ℚ)+Module.finrank ℚ S+Module.finrank ℚ W₀ := by exact_mod_cast I
  have max' : (Module.finrank ℚ Y:ℚ)≤Module.finrank ℚ S := by exact_mod_cast hmax
  change (Module.finrank ℚ X₁:ℚ)≤(8/10)*momentL G D r (X^2)
  refine second_start_rank_finish P0 p₂ hd hx (by linarith only [I',max']) ?_
  have ⟨H₁,H₂⟩ := second_start_graph_moments hG hr hm hmean
  rcases second_start_cut G D K hr hn norm depth x1 w0 cw hm hG with H|H
  · exact Or.inl (by linarith only [H,H₁])
  · exact Or.inr (H.trans H₂)

theorem second_start_cap_of_exact {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card)
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    (a b : Fin n → ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D)))
    (P0 : 0≤momentL G D r X)
    (p₂ : (362/1000)*momentL G D r X≤momentL G D r (X^2))
    (hd : (774/1000)*momentL G D r X≤(F.card:ℚ))
    (hx : (Module.finrank ℚ ((faceSpan F).map (contraction a)):ℚ)≤(49/100)*momentL G D r X)
    (hmax : Module.finrank ℚ ((faceSpan F).map (contraction b))≤
      Module.finrank ℚ ((faceSpan F).map (contraction a))) :
    (Module.finrank ℚ (((faceSpan F).map (contraction a)).map (contraction b)):ℚ)≤
      (8/10)*momentL G D r (X^2) := by
  let K := (ExteriorAmbient.forestKernel G D a).kernelAgain b
  let U := faceSpan (K:=ℚ) F
  let S := U.map (contraction a)
  let X₁ := S.map (contraction b)
  let W₀ := CycleSpace (contraction b) (CycleSpace (contraction a) U)
  have nn : 2*r≤n := by have H := Finset.card_le_univ D; rw [Fintype.card_fin] at H; omega
  have Adm : IsAdmissible G D (2*r:ℤ) := by
    change MinRankOn G D (2*r:ℤ).toNat
    simpa only [show (2*r:ℤ).toNat=2*r by omega] using hm
  have Norm := ExteriorAmbient.forestBicycle_normalization G D a b (2*r-2) exa exb
  rw [show ((2*r-2+2:ℕ):ℤ)=2*r by omega] at Norm
  have Dep := ExteriorAmbient.forestBicycle_depth_of_exact hG nn hm a b exa exb
  have Hmean := forest_third_moment_upper hG (by omega) Adm hn
  have hmean := Hmean.trans (mul_le_mul_of_nonneg_right (by norm_num : (38766/100000:ℚ)≤40/100)
    (by linarith only [P0,p₂]))
  have Uf : U≤degreeSpace G D r := Submodule.span_mono (Set.image_mono hF)
  have zU : WedgeZero U U := faceSpan_wedgeZero_of_intersecting F (by omega)
    (fun S h => (mem_degreeFaces.mp (hF h)).2.2) hI
  have Dr : r-2+2=r := by omega
  have dr : r-2+1=r-1 := by omega
  have Xa : S≤degreeSpace G D (r-1) := by
    exact (Submodule.map_mono (show U≤degreeSpace G D (r-1+1) by rwa [show r-1+1=r by omega])).trans
      (contraction_map_degree_le G D a (r-1))
  have Xd : X₁≤degreeSpace G D (r-2) :=
    (Submodule.map_mono (dr.symm ▸ Xa)).trans (contraction_map_degree_le G D b (r-2))
  have x1 : X₁≤K.rational.piece (r-2) := by
    intro w wh
    obtain ⟨u,uh,rfl⟩ := Submodule.mem_map.mp wh
    obtain ⟨t,th,rfl⟩ := Submodule.mem_map.mp uh
    change contraction b (contraction a t)∈CycleSpace (contraction b) (CycleSpace (contraction a) (degreeSpace G D (r-2)))
    have antic : contraction a (contraction b (contraction a t))= -contraction b (contraction a (contraction a t)) :=
      DFunLike.congr_fun (contraction_anticomm b a) (contraction a t)
    have sa : contraction a (contraction a t)=0 := contraction_sq_eq_zero a t
    have sb : contraction b (contraction b (contraction a t))=0 :=
      contraction_sq_eq_zero b (contraction a t)
    exact mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr ⟨Xd wh,by rw [antic,sa,map_zero,neg_zero]⟩,sb⟩
  have w0 : W₀≤K.rational.piece r := by
    intro w wh
    obtain ⟨hw,hb⟩ := mem_cycleSpace.mp wh
    obtain ⟨hU,ha⟩ := mem_cycleSpace.mp hw
    exact mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr ⟨Uf hU,ha⟩,hb⟩
  have WC : WedgeZero X₁ W₀ :=
    (contracted_parts_wedgeZero G D (r-2) U (Dr.symm ▸ Uf) zU a b).2.2.1
  exact second_start_cap_of_ambient hG hr nn Adm a b K Norm Dep hmean P0 p₂ hd hx hmax x1 w0 WC

#print axioms second_start_cap_of_exact

theorem second_start_cap_of_pairs {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card)
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    {p q x y p' q' x' y' : Fin n} (e1 : SupportEdge G D p q x y)
    (e2 : SupportEdge G D p' q' x' y')
    (dis : Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'})
    (a b : Fin n → ℚ) (ax : a x≠0) (ay : a y≠0)
    (m1 : minor a b x x'≠0) (m2 : minor a b y x'≠0)
    (m3 : minor a b x y'≠0) (m4 : minor a b y y'≠0)
    (P0 : 0≤momentL G D r X)
    (p₂ : (362/1000)*momentL G D r X≤momentL G D r (X^2))
    (hd : (774/1000)*momentL G D r X≤(F.card:ℚ))
    (hx : (Module.finrank ℚ ((faceSpan F).map (contraction a)):ℚ)≤(49/100)*momentL G D r X)
    (hmax : Module.finrank ℚ ((faceSpan F).map (contraction b))≤
      Module.finrank ℚ ((faceSpan F).map (contraction a))) :
    (Module.finrank ℚ (((faceSpan F).map (contraction a)).map (contraction b)):ℚ)≤
      (8/10)*momentL G D r (X^2) := by
  let L := CovectorField (Fin n)
  let A := fun u => algebraMap ℚ L (a u)
  let B := fun u => algebraMap ℚ L (b u)
  have ax' : A x≠0 := by simpa [A] using ax
  have ay' : A y≠0 := by simpa [A] using ay
  have mm {u w : Fin n} (h : minor a b u w≠0) : minor A B u w≠0 := by
    change algebraMap ℚ L (a u)*algebraMap ℚ L (b w)-
      algebraMap ℚ L (a w)*algebraMap ℚ L (b u)≠0
    rw [← map_mul,← map_mul,← map_sub]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ L)).mpr h
  have dn {u w : Fin n} (hu : u∈({p,q,x,y}:Finset (Fin n))) (hw : w∈({p',q',x',y'}:Finset (Fin n))) :
      u≠w := fun he => Finset.disjoint_left.mp dis hu (he ▸ hw)
  have Ea := e1.exact A ax' ay'
  have Eb : ExactOn (contraction B) (CycleSpace (contraction A) (forestSpan G D)) := by
    exact exact_second_of_available_pairs (Or.inl e1) (Or.inl e2)
      (dn (by simp) (by simp)) (dn (by simp) (by simp))
      (dn (by simp) (by simp)) (dn (by simp) (by simp))
      ((dn (by simp) (by simp)).symm) ((dn (by simp) (by simp)).symm)
      ((dn (by simp) (by simp)).symm) ((dn (by simp) (by simp)).symm)
      A B ax' ay' (mm m1) (mm m2) (mm m3) (mm m4)
  exact second_start_cap_of_exact hG hr hm hn hF hI a b Ea Eb P0 p₂ hd hx hmax

#print axioms second_start_cap_of_pairs

theorem tree_large_counterexample_second_start {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hcell : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hBad : (maxStar G r:ℚ)<F.card)
    {p q x y p' q' x' y' : Fin n} (e1 : SupportEdge G Finset.univ p q x y)
    (e2 : SupportEdge G Finset.univ p' q' x' y')
    (dis : Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'})
    (a : Fin n → ℚ) (ax : a x≠0) (ay : a y≠0)
    (hx : (familyContractionRank F a:ℚ)≤(49/100)*c1P G r)
    (hmax : familyContractionRank F (supportCovector {x',y'})≤familyContractionRank F a) :
    (Module.finrank ℚ (((faceSpan F).map (contraction a)).map (contraction (supportCovector {x',y'}))):ℚ)≤
      (8/10)*momentL G Finset.univ r (X^2) := by
  obtain ⟨hr,ht,_,Q0,Q1,_,_,_⟩ :=
    tree_large_counterexample_window hG r22 hm hcell root hF hI hBad
  have H : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn := IsTree_four_mul_le_card hG H
  have hD : F⊆degreeFaces G Finset.univ r := fun A h => mem_degreeFaces.mpr
    ⟨Finset.subset_univ _,(hF A h).2,(hF A h).1⟩
  have Adm : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have PP := c1P_pos hG.isAcyclic (by omega : 0<r) Adm
  have pa : (362/1000)*c1P G r≤momentL G Finset.univ r (X^2) := by
    apply (le_div_iff₀ PP).mp
    rw [pow_two]
    exact ht.le
  have qBound : (774/1000:ℚ)<c1Q G r := Q0.trans_le Q1
  have pd : (774/1000)*c1P G r≤(F.card:ℚ) :=
    ((lt_div_iff₀ PP).mp qBound).le.trans hBad.le
  let b : Fin n → ℚ := supportCovector {x',y'}
  have bv (w : Fin n) (hw : w∈({x',y'}:Finset (Fin n))) : b w=1 := by simp [b,supportCovector,hw]
  have bz (w : Fin n) (hw : w∈({p,q,x,y}:Finset (Fin n))) : b w=0 := by
    have H : w∉({x',y'}:Finset (Fin n)) := fun h =>
      Finset.disjoint_left.mp dis hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    simp [b,supportCovector,H]
  have mm {u w : Fin n} (hu : u∈({p,q,x,y}:Finset (Fin n))) (hw : w∈({x',y'}:Finset (Fin n)))
      (nz : a u≠0) : minor a b u w≠0 := by
    unfold minor
    simpa [bv w hw,bz u hu] using nz
  exact second_start_cap_of_pairs hG.isAcyclic hr hm hn hD hI e1 e2 dis a b ax ay
    (mm (by simp) (by simp) ax) (mm (by simp) (by simp) ay)
    (mm (by simp) (by simp) ax) (mm (by simp) (by simp) ay) PP.le pa pd hx hmax

#print axioms tree_large_counterexample_second_start

end HTTrees.Exterior
