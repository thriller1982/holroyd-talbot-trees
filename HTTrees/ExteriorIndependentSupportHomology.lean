module

public import HTTrees.ExteriorMaskExact
public import HTTrees.ExteriorDimensionDefect
public import HTTrees.ExteriorPencil

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped BigOperators PowerSeries

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def dominatingOutsideFaces (G : SimpleGraph V) (D C : Finset V) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact (degreeFaces G (D \ C) k).filter (fun B => maskedDomain G D C B=∅)

theorem mem_dominatingOutsideFaces {G : SimpleGraph V} {D C B : Finset V} {k : ℕ} :
    B∈dominatingOutsideFaces G D C k ↔
      B⊆D \ C ∧ Independent G B ∧ B.card=k ∧ maskedDomain G D C B=∅ := by
  classical
  simp only [dominatingOutsideFaces,Finset.mem_filter,mem_degreeFaces,and_assoc]

private theorem mask_ne_empty_of_mem {G : SimpleGraph V} {D C B s : Finset V} {k : ℕ}
    (hB : B⊆D \ C) (hW : maskedDomain G D C B=∅) (hs : s∈maskFaces G D C B k) : s=B := by
  obtain ⟨hsD,hsI,_,hsB⟩ := mem_maskFaces.mp hs
  have H (x : V) (hx : x∈s) : x∉C := by
    intro hxC
    have Hx : x∈maskedDomain G D C B := by
      refine mem_maskedDomain.mpr ⟨hsD hx,hxC,fun y hy ha => ?_⟩
      rw [← hsB,Finset.mem_sdiff] at hy
      exact hsI hx hy.1 ha.ne ha
    rw [hW] at Hx
    exact Finset.notMem_empty x Hx
  rw [← hsB]
  exact (Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr H)).symm

private theorem empty_mask_degree_eq_singleton {G : SimpleGraph V} {D C B : Finset V}
    {k : ℕ} (hB : B⊆D \ C) (hW : maskedDomain G D C B=∅)
    (hBI : Independent G B) :
    maskFaces G D C B k = if B.card=k then {B} else ∅ := by
  classical
  ext s
  constructor
  · intro hs
    have E := mask_ne_empty_of_mem hB hW hs
    subst s
    simp [(mem_maskFaces.mp hs).2.2.1]
  · intro hs
    by_cases h : B.card=k
    · have E : s=B := by simpa [h] using hs
      subst s
      exact mem_maskFaces.mpr ⟨hB.trans Finset.sdiff_subset,hBI,h,
        Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr
          (fun x hx => (Finset.mem_sdiff.mp (hB hx)).2))⟩
    · simp [h] at hs

private theorem projection_mem_boundary_or_representative {G : SimpleGraph V} (D C : Finset V)
    (hC : Independent G C) (a : V → L) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0)
    {k : ℕ} {u : E L V} (hu : u∈degreeSpace G D k) (huc : contraction a u=0)
    {B : Finset V} (hB : B∈(D \ C).powerset) :
    maskProjection C B u∈
      FirstImage (contraction a) (degreeSpace G D (k+1)) ⊔ faceSpan (dominatingOutsideFaces G D C k) := by
  classical
  let W := maskedDomain G D C B
  have hp := maskProjection_mem (C:=C) (B:=B) hu
  have hpc : contraction a (maskProjection C B u)=0 := by
    rw [← maskProjection_contraction a C B ha,huc,map_zero]
  have hB := Finset.mem_powerset.mp hB
  have hBC : Disjoint B C := Finset.disjoint_left.mpr
    (fun x hx => (Finset.mem_sdiff.mp (hB hx)).2)
  by_cases hBI : Independent G B
  · by_cases hW : W=∅
    · rw [empty_mask_degree_eq_singleton hB hW hBI] at hp
      by_cases hBk : B.card=k
      · have H : faceSpan (K:=L) ({B} : Finset (Finset V)) ≤
            faceSpan (dominatingOutsideFaces G D C k) :=
          Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr
            (mem_dominatingOutsideFaces.mpr ⟨hB,hBI,hBk,hW⟩))))
        exact (le_sup_right (a:=FirstImage (contraction a) (degreeSpace G D (k+1)))) (H
          (by simpa only [if_pos hBk] using hp))
      · rw [if_neg hBk] at hp
        rw [show maskProjection C B u=0 by simpa [faceSpan] using hp]
        exact Submodule.zero_mem _
    · by_cases hBk : B.card≤k
      · let i := k-B.card
        have hi : B.card+i=k := Nat.add_sub_of_le hBk
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hW
        have hxd := mem_maskedDomain.mp hx
        have hIso : ∀ y∈W, ¬ G.Adj x y := fun y hy e =>
          hC hxd.2.1 (mem_maskedDomain.mp hy).2.1 e.ne e
        have ha' := hn x (Finset.mem_inter.mpr ⟨hxd.1,hxd.2.1⟩)
        obtain ⟨p,hp',hpc'⟩ := wedgeMask_exact_at (hB.trans Finset.sdiff_subset) hBC hBI a ha i
          (fun z hz hzc => contraction_exact_degree_of_isolated G W hx hIso a ha' hz hzc)
          (hi.symm ▸ hp) hpc
        refine (le_sup_left (b:=faceSpan (K:=L) (dominatingOutsideFaces G D C k)))
          (show maskProjection C B u∈FirstImage (contraction a) (degreeSpace G D (k+1)) from
            ⟨p,maskSpan_le_degree G D C B _ ?_,hpc'⟩)
        simpa only [← Nat.add_assoc,hi] using hp'
      · have hnone : maskFaces G D C B k=∅ := Finset.eq_empty_iff_forall_notMem.2 (by
          intro s hs
          obtain ⟨_,_,hsk,hsB⟩ := mem_maskFaces.mp hs
          exact hBk ((Finset.card_le_card (show B⊆s from hsB ▸ Finset.sdiff_subset)).trans_eq hsk))
        rw [show maskProjection C B u=0 by simpa [hnone,faceSpan] using hp]
        exact Submodule.zero_mem _
  · have hnone : maskFaces G D C B k=∅ := Finset.eq_empty_iff_forall_notMem.2 (by
      intro s hs
      obtain ⟨_,hsI,_,hsB⟩ := mem_maskFaces.mp hs
      exact hBI (hsI.mono (hsB ▸ Finset.sdiff_subset)))
    rw [show maskProjection C B u=0 by simpa [hnone,faceSpan] using hp]
    exact Submodule.zero_mem _

theorem dominatingOutsideFaces_cycle_le {G : SimpleGraph V} (D C : Finset V)
    (a : V → L) (ha : ∀ x∉C, a x=0) (k : ℕ) :
    faceSpan (dominatingOutsideFaces G D C k) ≤ CycleSpace (contraction a) (degreeSpace G D k) := by
  apply Submodule.span_le.mpr
  rintro u ⟨s,hs,rfl⟩
  obtain ⟨hsD,hsI,hsk,_⟩ := mem_dominatingOutsideFaces.mp hs
  refine mem_cycleSpace.mpr ⟨basis_mem_faceSpan (mem_degreeFaces.mpr
    ⟨hsD.trans Finset.sdiff_subset,hsI,hsk⟩),?_⟩
  rw [contraction_basis]
  apply Finset.sum_eq_zero
  intro x hx
  simp [ha x (Finset.mem_sdiff.mp (hsD hx)).2]

theorem independent_support_cycle_eq_sup {G : SimpleGraph V} (D C : Finset V)
    (hC : Independent G C) (a : V → L) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0) (k : ℕ) :
    CycleSpace (contraction a) (degreeSpace G D k) =
      FirstImage (contraction a) (degreeSpace G D (k+1)) ⊔ faceSpan (dominatingOutsideFaces G D C k) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨huD,huc⟩ := mem_cycleSpace.mp hu
    rw [← maskProjection_sum G D C huD]
    exact Submodule.sum_mem _ (fun B hB =>
      projection_mem_boundary_or_representative D C hC a ha hn huD huc hB)
  · exact sup_le (image_le_kernel (fun _ hx => contraction_mem_degreeSpace G D a k hx)
      (contraction_sq_eq_zero a)) (dominatingOutsideFaces_cycle_le D C a ha k)

theorem independent_support_dominating_disjoint {G : SimpleGraph V} (D C : Finset V)
    (a : V → L) (ha : ∀ x∉C, a x=0) (k : ℕ) :
    Disjoint (FirstImage (contraction a) (degreeSpace G D (k+1)))
      (faceSpan (dominatingOutsideFaces G D C k)) := by
  rw [disjoint_iff_inf_le]
  intro u hu
  obtain ⟨⟨z,hz,rfl⟩,hu⟩ := Submodule.mem_inf.mp hu
  rw [Submodule.mem_bot]
  have hu' := (mem_cycleSpace.mp (dominatingOutsideFaces_cycle_le D C a ha k hu)).1
  rw [← maskProjection_sum G D C hu']
  apply Finset.sum_eq_zero
  intro B hB
  by_cases h : B∈dominatingOutsideFaces G D C k
  · obtain ⟨hB,hBI,hk,hW⟩ := mem_dominatingOutsideFaces.mp h
    have Hp := maskProjection_mem (C:=C) (B:=B) hz
    rw [empty_mask_degree_eq_singleton hB hW hBI,if_neg (by omega)] at Hp
    have E : maskProjection C B z=0 := by simpa [faceSpan] using Hp
    rw [maskProjection_contraction a C B ha,E,map_zero]
  · clear hz
    generalize contraction a z = u at hu ⊢
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s,hs,rfl⟩ := hw
      have Hd := (mem_dominatingOutsideFaces.mp hs).1
      have He : s \ C=s :=
        Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr
          (fun y hy => (Finset.mem_sdiff.mp (Hd hy)).2))
      have hne : s≠B := fun e => h (e ▸ hs)
      rw [maskProjection_basis,He,if_neg hne]
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul c x _ hx => simp [hx]

#print axioms independent_support_cycle_eq_sup
#print axioms independent_support_dominating_disjoint

end HTTrees.Exterior
