module

public import HTTrees.ExteriorDeletionHomologyDegree

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

theorem hasDegreeHomology_closed_iff {G : SimpleGraph V} {D : Finset V} {v leaf : V}
    (hv : v∈D) (hl : leaf∈D.erase v)
    (hi : ∀ y∈D.erase v, ¬ G.Adj leaf y) (a : V → L) (ha : a leaf≠0) (k : ℕ) :
    HasDegreeHomology G D a (k+1) ↔ HasDegreeHomology G (outsideClosed G D v) a k := by
  constructor
  · rintro ⟨w,hw,hwc,hn⟩
    refine ⟨coordinate L v w,coordinate_mem_outsideClosed G D v k hw,?_,?_⟩
    · have h := coordinate_anticomm_contraction v a w
      rw [hwc,map_zero,zero_eq_neg] at h
      exact h
    · rintro ⟨z,hz,hzc⟩
      exact hn (boundary_of_projected_boundary a hv hl hi ha hw hwc hz hzc)
  · rintro ⟨w,hw,hwc,hn⟩
    obtain ⟨t,ht,htc,htv⟩ := lift_link_cycle a hv hl hi ha hw hwc
    refine ⟨t,ht,htc,?_⟩
    rintro ⟨p,hp,hpc⟩
    apply hn
    refine ⟨-coordinate L v p,Submodule.neg_mem _ (coordinate_mem_outsideClosed G D v (k+1) hp),?_⟩
    have H := coordinate_anticomm_contraction v a p
    rw [hpc,htv] at H
    simpa only [map_neg] using H.symm

theorem noDegreeZeroHomology_of_leaf {G : SimpleGraph V} {D : Finset V} {v leaf : V}
    (hl : leaf∈D.erase v) (hi : ∀ y∈D.erase v, ¬ G.Adj leaf y)
    (a : V → L) (ha : a leaf≠0) : ¬ HasDegreeHomology G D a 0 := by
  rintro ⟨w,hw,hwc,hn⟩
  have H : coordinate L v w=0 := contraction_degree_zero G D _ hw
  have hw' := degreeSpace_mem_erase_of_coordinate_zero G D v 0 hw H
  obtain ⟨p,hp,hpc⟩ := contraction_exact_degree_of_isolated G (D.erase v) hl hi a ha hw' hwc
  exact hn ⟨p,degreeSpace_mono G (Finset.erase_subset _ _) _ hp,hpc⟩

theorem hasDegreeHomology_empty_iff (G : SimpleGraph V) (a : V → L) (k : ℕ) :
    HasDegreeHomology G ∅ a k ↔ k=0 := by
  classical
  have H (r : ℕ) (h : r≠0) : degreeSpace (K:=L) G ∅ r=⊥ :=
    by simp [degreeSpace,degreeFaces_empty,h,faceSpan]
  constructor
  · rintro ⟨w,hw,_,hn⟩
    by_contra e
    rw [H k e,Submodule.mem_bot] at hw
    exact hn ⟨0,Submodule.zero_mem _,by rw [map_zero,hw]⟩
  · rintro rfl
    have hb : (∅ : Finset V)∈degreeFaces G ∅ 0 := by rw [degreeFaces_empty]; simp
    refine ⟨faceBasis ∅,basis_mem_faceSpan hb,contraction_degree_zero G ∅ _ (basis_mem_faceSpan hb),?_⟩
    rintro ⟨p,hp,hpc⟩
    rw [H 1 (by decide),Submodule.mem_bot] at hp
    rw [hp,map_zero] at hpc
    exact (faceBasis (K:=L) (V:=V)).ne_zero ∅ hpc.symm

#print axioms hasDegreeHomology_closed_iff
#print axioms hasDegreeHomology_empty_iff

end HTTrees.Exterior
