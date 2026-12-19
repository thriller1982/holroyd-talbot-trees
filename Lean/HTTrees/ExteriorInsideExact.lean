module

public import HTTrees.ExteriorInsideGrading
public import HTTrees.ExteriorMaskConcentration
public import HTTrees.BicomplexQuotient

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [LinearOrder V]

theorem insideProj_maskProjection (C B : Finset V) (i : ℕ) (u : E L V) :
    insideProj C i (maskProjection C B u)=maskProjection C B (insideProj C i u) := by
  have E : (insideProj (L:=L) C i).comp (maskProjection C B) =
      (maskProjection C B).comp (insideProj C i) := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    by_cases h : s \ C=B <;> by_cases k : (s∩C).card=i <;> simp [h,k]
  exact DFunLike.congr_fun E u

theorem insideProj_maskSpan_eq_zero {G : SimpleGraph V} {D C B : Finset V} {k i : ℕ}
    (hne : B.card+i≠k) {w : E L V} (hw : w∈faceSpan (maskFaces G D C B k)) :
    insideProj C i w=0 := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    obtain ⟨_,_,hsk,hsB⟩ := mem_maskFaces.mp hs
    have H := Finset.card_sdiff_add_card_inter s C
    rw [hsB,hsk] at H
    rw [insideProj_basis,if_neg (by omega)]
  | zero => simp
  | add z y _ _ hz hy => simp [hz,hy]
  | smul c z _ hz => simp [hz]

theorem exact_pure_inside_of_masks {G : SimpleGraph V} (D C : Finset V)
    (a : V → L) (ha : ∀ x∉C, a x=0) {k i : ℕ}
    (hH : ∀ B⊆D \ C, Independent G B → ¬ HasDegreeHomology G (maskedDomain G D C B) a i)
    {w : E L V} (hw : w∈degreeSpace G D k) (hwp : insideProj C i w=w) (hwc : contraction a w=0) :
    ∃ z∈degreeSpace G D (k+1), insideProj C (i+1) z=z ∧ contraction a z=w := by
  classical
  have E (B : Finset V) (hB : B∈(D \ C).powerset) :
      ∃ v∈degreeSpace G D (k+1), contraction a v=maskProjection C B w := by
    have hp := maskProjection_mem (C:=C) (B:=B) hw
    have hz : contraction a (maskProjection C B w)=0 := by
      rw [← maskProjection_contraction a C B ha,hwc,map_zero]
    have hBD := Finset.mem_powerset.mp hB
    by_cases hi : B.card+i=k
    · by_cases hIB : Independent G B
      · have hBC : Disjoint B C := Finset.disjoint_left.mpr
          (fun x hx hy => (Finset.mem_sdiff.mp (hBD hx)).2 hy)
        obtain ⟨p,hp',hpc⟩ := wedgeMask_exact_at (hBD.trans Finset.sdiff_subset) hBC hIB a ha i
          (fun z hz hzc => by
            by_contra hn
            exact hH B hBD hIB ⟨z,hz,hzc,hn⟩) (hi.symm ▸ hp) hz
        exact ⟨p,maskSpan_le_degree G D C B _ (show p∈faceSpan (maskFaces G D C B (k+1))
          from by simpa only [← Nat.add_assoc,hi] using hp'),hpc⟩
      · have hnone : maskFaces G D C B k=∅ := Finset.eq_empty_iff_forall_notMem.2 (by
          intro s hs
          obtain ⟨_,hsI,_,hsB⟩ := mem_maskFaces.mp hs
          exact hIB (hsI.mono (hsB ▸ Finset.sdiff_subset)))
        simp [hnone,faceSpan] at hp
        exact ⟨0,Submodule.zero_mem _,by rw [map_zero,hp]⟩
    · have hpz := insideProj_maskSpan_eq_zero hi hp
      rw [insideProj_maskProjection C B i,hwp] at hpz
      exact ⟨0,Submodule.zero_mem _,by rw [map_zero,hpz]⟩
  obtain ⟨z,hz,hzc⟩ := exterior_exact_at_of_mask_projections D C a k hw E
  refine ⟨insideProj C (i+1) z,insideProj_degreeSpace C G D _ _ hz,?_ ,?_⟩
  · rw [insideProj_orthogonal,if_pos rfl]
  · rw [← insideProj_contraction a C ha,hzc,hwp]

theorem exterior_inside_exact_piece {G : SimpleGraph V} (D C : Finset V)
    (a b : V → L) (ha : ∀ x∉C, a x=0) (hb : ∀ x∈C, b x=0) {k i : ℕ}
    (hH : ∀ B⊆D \ C, Independent G B → ¬ HasDegreeHomology G (maskedDomain G D C B) a i) :
    (exteriorInsideGrading C a b ha hb).ExactPiece (degreeSpace G D k) (degreeSpace G D (k+1)) i :=
  fun _ hw hwp hwc => exact_pure_inside_of_masks D C a ha hH hw hwp hwc

#print axioms exterior_inside_exact_piece

end HTTrees.Exterior
