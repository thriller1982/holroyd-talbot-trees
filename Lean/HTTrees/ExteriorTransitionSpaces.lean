module

public import HTTrees.ExteriorRankAtAddition
public import HTTrees.ExteriorBranchFiltration
public import HTTrees.ExteriorCrossParts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def transitionX (F : Finset (Finset V)) (v : V) (a : V → L) : Submodule L (E L V) :=
  (splitAbsent F v).map (contraction a)

noncomputable def transitionY (F : Finset (Finset V)) (v : V) (a : V → L) : Submodule L (E L V) :=
  (splitPresent F v).map (contraction a)

noncomputable def transitionW (F : Finset (Finset V)) (v : V) (a : V → L) : Submodule L (E L V) :=
  CycleSpace (contraction a) (splitAbsent F v)

noncomputable def transitionV (F : Finset (Finset V)) (v : V) (a : V → L) : Submodule L (E L V) :=
  CycleSpace (contraction a) (splitPresent F v)

noncomputable def transitionX₀ (G : SimpleGraph V) (D : Finset V) (F : Finset (Finset V)) (v : V)
    (a : V → L) (k : ℕ) : Submodule L (E L V) :=
  transitionX F v a ⊓ degreeSpace G (outsideClosed G D v) (k+1)

theorem splitAbsent_le_degreeSpace {G : SimpleGraph V} {D : Finset V} {F : Finset (Finset V)}
    {r : ℕ} (hF : ∀ s∈F, s∈degreeFaces G D r) (v : V) :
    (splitAbsent (L:=L) F v)≤degreeSpace G (D.erase v) r := by
  apply Submodule.span_mono
  rintro z ⟨s,hs,rfl⟩
  obtain ⟨hsF,hsv⟩ := Finset.mem_filter.mp (show s∈F.filter (v∉·) from hs)
  obtain ⟨hsD,hsI,hsK⟩ := mem_degreeFaces.mp (hF s hsF)
  exact ⟨s,mem_degreeFaces.mpr
    ⟨fun x hx => Finset.mem_erase.mpr ⟨fun e => hsv (e ▸ hx),hsD hx⟩,hsI,hsK⟩,rfl⟩

theorem splitPresent_le_degreeSpace {G : SimpleGraph V} {D : Finset V} {F : Finset (Finset V)}
    {k : ℕ} (hF : ∀ s∈F, s∈degreeFaces G D (k+1)) (v : V) :
    (splitPresent (L:=L) F v)≤degreeSpace G (outsideClosed G D v) k := by
  apply Submodule.span_mono
  rintro z ⟨s,hs,rfl⟩
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (show s∈deletedFamily F v from hs)
  obtain ⟨htF,htv⟩ := Finset.mem_filter.mp ht
  obtain ⟨htD,htI,htK⟩ := mem_degreeFaces.mp (hF t htF)
  refine ⟨t.erase v,mem_degreeFaces.mpr
    ⟨?_,htI.mono (Finset.erase_subset _ _),by rw [Finset.card_erase_of_mem htv,htK]; omega⟩,rfl⟩
  intro x hx
  obtain ⟨hne,hxt⟩ := Finset.mem_erase.mp hx
  exact mem_outsideClosed.mpr ⟨htD hxt,hne,htI htv hxt hne.symm⟩

theorem split_wedge_relations {F : Finset (Finset V)} (v : V) (hF : Intersecting F)
    (hne : ∀ s∈F, s.Nonempty) :
    WedgeZero (splitAbsent (L:=L) F v) (splitAbsent F v) ∧
    WedgeZero (splitAbsent (L:=L) F v) (splitPresent F v) ∧
    WedgeZero (splitPresent (L:=L) F v) (splitAbsent F v) := by
  have H (s t : Finset V) (hs : s∈F) (ht : t∈F) : ¬ Disjoint s t := by
    intro d
    by_cases e : s=t
    · subst t
      obtain ⟨x,hx⟩ := hne s hs
      exact Finset.disjoint_left.mp d hx hx
    · obtain ⟨x,hx,hy⟩ := hF s hs t ht e
      exact Finset.disjoint_left.mp d hx hy
  constructor
  · intro x hx y hy
    exact faceSpan_mul_eq_zero
      (fun s hs t ht => H s t (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1) hx hy
  have E (s t : Finset V) (hs : s∈F.filter (v∉·)) (ht : t∈deletedFamily F v) :
      ¬ Disjoint s t := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hsF,hsv⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpF,hpv⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,hxp⟩ := hF s hsF p hpF (fun e => hsv (e.symm ▸ hpv))
    intro hd
    exact Finset.disjoint_left.mp hd hx (Finset.mem_erase.mpr ⟨fun e => hsv (e ▸ hx),hxp⟩)
  constructor
  · intro x hx y hy
    exact faceSpan_mul_eq_zero (fun s hs t ht => E s t hs ht) hx hy
  · intro x hx y hy
    exact faceSpan_mul_eq_zero (fun s hs t ht h => E t s ht hs h.symm) hx hy

theorem transition_space_memberships {G : SimpleGraph V} {D : Finset V} {F : Finset (Finset V)} {k : ℕ}
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (v : V) (a : V → L) :
    transitionX F v a≤FirstImage (contraction a) (degreeSpace G (D.erase v) (k+2)) ∧
    transitionY F v a≤FirstImage (contraction a) (degreeSpace G (outsideClosed G D v) (k+1)) ∧
    transitionW F v a≤FirstKernel (contraction a) (degreeSpace G (D.erase v) (k+2)) ∧
    transitionV F v a≤FirstKernel (contraction a) (degreeSpace G (outsideClosed G D v) (k+1)) := by
  have h0 := splitAbsent_le_degreeSpace (L:=L) hF v
  have h1 := splitPresent_le_degreeSpace (L:=L) hF v
  exact ⟨Submodule.map_mono h0,Submodule.map_mono h1,inf_le_inf h0 le_rfl,inf_le_inf h1 le_rfl⟩

theorem transition_wedge_relations {G : SimpleGraph V} {D : Finset V} {F : Finset (Finset V)} {k : ℕ}
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (hI : Intersecting F) (v : V) (a : V → L) :
    let X := transitionX F v a
    let Y := transitionY F v a
    let W := transitionW F v a
    let V := transitionV F v a
    let X₀ := transitionX₀ G D F v a k
    WedgeZero Y W ∧ WedgeZero X V ∧ WedgeZero (X⊔V) W ∧ WedgeZero (X₀⊔V) (X₀⊓V) := by
  have hne (s : Finset V) (hs : s∈F) : s.Nonempty := by
    have H := (mem_degreeFaces.mp (hF s hs)).2.2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨h00,h01,h10⟩ := split_wedge_relations (L:=L) v hI hne
  have h0 := homogeneous_mono (degreeSpace_homogeneous (L:=L) G (D.erase v) _) (splitAbsent_le_degreeSpace hF v)
  have h1 := homogeneous_mono (degreeSpace_homogeneous (L:=L) G (outsideClosed G D v) _) (splitPresent_le_degreeSpace hF v)
  have hYW : WedgeZero (transitionY F v a) (transitionW F v a) :=
    wedgeZero_contraction_left h1 h10 a
  have hXV : WedgeZero (transitionX F v a) (transitionV F v a) :=
    wedgeZero_contraction_left h0 h01 a
  have hVX : WedgeZero (transitionV F v a) (transitionX F v a) :=
    wedgeZero_contraction_right h1 h10 a
  have hXW : WedgeZero (transitionX F v a) (transitionW F v a) :=
    wedgeZero_contraction_left h0 h00 a
  have hVW : WedgeZero (transitionV F v a) (transitionW F v a) :=
    wedgeZero_mono h10 inf_le_left inf_le_left
  dsimp only
  refine ⟨hYW,hXV,?_,?_⟩
  · rintro x hx w hw
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul,hXW u hu w hw,hVW z hz w hw,add_zero]
  · rintro x hx w ⟨hw1,hw2⟩
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul,hXV u (Submodule.mem_inf.mp hu).1 w hw2,hVX z hz w (Submodule.mem_inf.mp hw1).1,add_zero]

theorem transitionX₀_le_image {G : SimpleGraph V} {D : Finset V} {F : Finset (Finset V)} {k : ℕ}
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (v : V) (a : V → L)
    (h : (∀ x∉outsideClosed G D v, a x=0) ∨
      ExactAt (contraction a) (degreeSpace G (outsideClosed G D v) (k+1))
        (degreeSpace G (outsideClosed G D v) (k+2))) :
    transitionX₀ G D F v a k≤FirstImage (contraction a) (degreeSpace G (outsideClosed G D v) (k+2)) := by
  have hJD : outsideClosed G D v⊆D.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hx).2.1,(mem_outsideClosed.mp hx).1⟩
  rintro x ⟨hx,hxJ⟩
  have hxI := (transition_space_memberships hF v a).1 hx
  have hc : contraction a x=0 := by
    obtain ⟨z,hz,rfl⟩ := hxI
    exact contraction_sq_eq_zero a z
  rcases h with ha | hE
  · rw [← exterior_image_inf_kernel_of_support G hJD a ha]
    exact ⟨hxI,mem_cycleSpace.mpr ⟨hxJ,hc⟩⟩
  · exact hE x (mem_cycleSpace.mpr ⟨hxJ,hc⟩)

#print axioms transition_space_memberships
#print axioms transition_wedge_relations
#print axioms transitionX₀_le_image

end HTTrees.Exterior
