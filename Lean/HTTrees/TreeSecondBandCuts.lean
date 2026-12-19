module

public import HTTrees.TreeSecondStartAssemble

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

/-- The two simultaneous cross cuts used for J5, both measured in the
same twice-contracted ambient. -/
theorem second_band_cross_cuts {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 2*r≤n)
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    (a b : Fin n → ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))) :
    let U := faceSpan (K:=ℚ) F
    let S := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let X₁ := S.map (contraction b)
    let X₀ := CycleSpace (contraction b) S
    let W₁ := W.map (contraction b)
    let W₀ := CycleSpace (contraction b) W
    let H := forestH G D (2*r:ℤ)
    ∃ s t : ℚ, 0≤s ∧ s≤1 ∧ 0≤t ∧ t≤1 ∧
      (Module.finrank ℚ X₁:ℚ)≤atomicQuotaMass H (r-2) r s ∧
      (Module.finrank ℚ X₀:ℚ)≤atomicQuotaMass H (r-1) (r-1) t ∧
      (Module.finrank ℚ W₀:ℚ)≤atomicQuotaMass H r (r-2) (1-s) ∧
      (Module.finrank ℚ W₁:ℚ)≤atomicQuotaMass H (r-1) (r-1) (1-t) := by
  let K := (ExteriorAmbient.forestKernel G D a).kernelAgain b
  let U := faceSpan (K:=ℚ) F
  let S := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  let X₁ := S.map (contraction b)
  let X₀ := CycleSpace (contraction b) S
  let W₁ := W.map (contraction b)
  let W₀ := CycleSpace (contraction b) W
  let H := forestH G D (2*r:ℤ)
  have Norm := ExteriorAmbient.forestBicycle_normalization G D a b (2*r-2) exa exb
  rw [show ((2*r-2+2:ℕ):ℤ)=2*r by omega] at Norm
  change K.normalization (2*r-2)=H at Norm
  have Dep : K.HasDepth (2*r-2) := ExteriorAmbient.forestBicycle_depth_of_exact hG hn hm a b exa exb
  have Uf : U≤degreeSpace G D r := Submodule.span_mono (Set.image_mono hF)
  have zU : WedgeZero U U := faceSpan_wedgeZero_of_intersecting F (by omega)
    (fun S h => (mem_degreeFaces.mp (hF h)).2.2) hI
  have Dr : r-2+2=r := by omega
  have dr : r-2+1=r-1 := by omega
  have Xa : S≤degreeSpace G D (r-1) :=
    (Submodule.map_mono (show U≤degreeSpace G D (r-1+1) by rwa [show r-1+1=r by omega])).trans
      (contraction_map_degree_le G D a (r-1))
  have Xd : X₁≤degreeSpace G D (r-2) :=
    (Submodule.map_mono (dr.symm ▸ Xa)).trans (contraction_map_degree_le G D b (r-2))
  have Wd : W₁≤degreeSpace G D (r-1) :=
    (Submodule.map_mono (show W≤degreeSpace G D (r-1+1) by
      rw [show r-1+1=r by omega]; exact inf_le_left.trans Uf)).trans
      (contraction_map_degree_le G D b (r-1))
  have xm : X₁≤K.rational.piece (r-2) := by
    intro w wh
    obtain ⟨u,uh,rfl⟩ := Submodule.mem_map.mp wh
    obtain ⟨z,zh,rfl⟩ := Submodule.mem_map.mp uh
    change contraction b (contraction a z)∈CycleSpace (contraction b) (CycleSpace (contraction a) (degreeSpace G D (r-2)))
    have antic := DFunLike.congr_fun (contraction_anticomm b a) (contraction a z)
    change contraction a (contraction b (contraction a z))= -contraction b (contraction a (contraction a z)) at antic
    exact mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr ⟨Xd wh,by
      rw [antic,contraction_sq_eq_zero a z,map_zero,neg_zero]⟩,contraction_sq_eq_zero b _⟩
  have w0 : W₀≤K.rational.piece r := by
    intro w wh
    obtain ⟨hw,hb⟩ := mem_cycleSpace.mp wh
    obtain ⟨hU,ha⟩ := mem_cycleSpace.mp hw
    exact mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr ⟨Uf hU,ha⟩,hb⟩
  have x0 : X₀≤K.rational.piece (r-1) := by
    intro w wh
    obtain ⟨hw,hb⟩ := mem_cycleSpace.mp wh
    obtain ⟨z,_,e⟩ := Submodule.mem_map.mp hw
    exact mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr ⟨Xa hw,by change contraction a w=0; rw [← e,contraction_sq_eq_zero a]⟩,hb⟩
  have w1 : W₁≤K.rational.piece (r-1) := by
    intro w wh
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp wh
    obtain ⟨hu,ha⟩ := mem_cycleSpace.mp hz
    have antic := DFunLike.congr_fun (contraction_anticomm b a) z
    change contraction a (contraction b z)= -contraction b (contraction a z) at antic
    exact mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr ⟨Wd wh,by change contraction a (contraction b z)=0; rw [antic,ha,map_zero,neg_zero]⟩,
      contraction_sq_eq_zero b _⟩
  have WC := contracted_parts_wedgeZero G D (r-2) U (Dr.symm ▸ Uf) zU a b
  obtain ⟨s,hs,S1,S2⟩ := K.atomic_cross_cut K (p:=r-2) (q:=r) (by omega) (by omega) (by omega)
    (by simpa only [show r-2+r=2*r-2 by omega] using Dep)
    (by simpa only [show r-2+r=2*r-2 by omega] using Dep) xm w0 WC.2.2.1
  obtain ⟨t,ht,T1,T2⟩ := K.atomic_cross_cut K (p:=r-1) (q:=r-1) (by omega) (by omega) (by omega)
    (by simpa only [show r-1+(r-1)=2*r-2 by omega] using Dep)
    (by simpa only [show r-1+(r-1)=2*r-2 by omega] using Dep) x0 w1 WC.2.2.2.1
  rw [ExteriorAmbient.atomicCutMass,show r-2+r=2*r-2 by omega,Norm] at S1
  rw [ExteriorAmbient.atomicCutMass,show r+(r-2)=2*r-2 by omega,Norm] at S2
  rw [ExteriorAmbient.atomicCutMass,show r-1+(r-1)=2*r-2 by omega,Norm] at T1 T2
  exact ⟨s,t,hs.bounds.1,hs.bounds.2,ht.bounds.1,ht.bounds.2,S1,T1,S2,T2⟩

#print axioms second_band_cross_cuts

end HTTrees.Exterior
