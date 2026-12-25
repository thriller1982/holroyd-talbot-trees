module

public import HTTrees.ExteriorLeibniz
public import HTTrees.ExteriorDegrees
public import HTTrees.ExteriorGradeProjection
public import HTTrees.ExteriorDeletionHomologyDegree

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def maskedDomain (G : SimpleGraph V) (D C B : Finset V) : Finset V := by
  classical
  exact (D∩C).filter (fun x => ∀ y∈B, ¬ G.Adj x y)

@[simp] theorem mem_maskedDomain {G : SimpleGraph V} {D C B : Finset V} {x : V} :
    x∈maskedDomain G D C B ↔ x∈D ∧ x∈C ∧ ∀ y∈B, ¬ G.Adj x y := by
  classical
  simp [maskedDomain,and_assoc]

noncomputable def maskFaces (G : SimpleGraph V) (D C B : Finset V) (k : ℕ) :
    Finset (Finset V) :=
  (degreeFaces G D k).filter (fun s => s \ C=B)

theorem mem_maskFaces {G : SimpleGraph V} {D C B s : Finset V} {k : ℕ} :
    s∈maskFaces G D C B k ↔ s⊆D ∧ Independent G s ∧ s.card=k ∧ s \ C=B := by
  simp only [maskFaces,Finset.mem_filter,mem_degreeFaces,and_assoc]

theorem maskFaces_eq_image {G : SimpleGraph V} {D C B : Finset V} {k : ℕ}
    (hB : B⊆D) (hBC : Disjoint B C) (hBI : Independent G B) :
    maskFaces G D C B (B.card+k) =
      (degreeFaces G (maskedDomain G D C B) k).image (fun s => B∪s) := by
  ext s
  rw [mem_maskFaces,Finset.mem_image]
  constructor
  · rintro ⟨hs,hi,hk,hm⟩
    have hu : B ∪ (s∩C) = s := by rw [← hm,Finset.sdiff_union_inter]
    have hd : Disjoint B (s∩C) := hBC.mono_right Finset.inter_subset_right
    have hcard := Finset.card_union_of_disjoint hd
    rw [hu,hk] at hcard
    refine ⟨s∩C, mem_degreeFaces.mpr ⟨?_,hi.mono Finset.inter_subset_left,by omega⟩,hu⟩
    intro x hx
    obtain ⟨hxs,hxc⟩ := Finset.mem_inter.mp hx
    refine mem_maskedDomain.mpr ⟨hs hxs,hxc,fun y hy hadj => ?_⟩
    rw [← hm,Finset.mem_sdiff] at hy
    exact hi hxs hy.1 hadj.ne hadj
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨htD,htI,htk⟩ := mem_degreeFaces.mp ht
    have htC : t⊆C := fun x hx => (mem_maskedDomain.mp (htD hx)).2.1
    have hdt := hBC.mono_right htC
    refine ⟨Finset.union_subset hB (fun x hx => (mem_maskedDomain.mp (htD hx)).1), ?_, ?_,?_⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact hBI hx hy hxy hadj
      · exact (mem_maskedDomain.mp (htD hy)).2.2 x hx hadj.symm
      · exact (mem_maskedDomain.mp (htD hx)).2.2 y hy hadj
      · exact htI hx hy hxy hadj
    · rw [Finset.card_union_of_disjoint hdt,htk]
    · ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun ⟨H,H'⟩ => H.elim id (fun e => (H' (htC e)).elim),
        fun hx => ⟨Or.inl hx, fun hx' => Finset.disjoint_left.mp hBC hx hx'⟩⟩

noncomputable def maskProjection (C B : Finset V) : E L V →ₗ[L] E L V :=
  faceBasis.constr L (fun s => if s \ C=B then faceBasis s else 0)

@[simp] theorem maskProjection_basis (C B s : Finset V) :
    maskProjection (L:=L) C B (faceBasis s) = if s \ C=B then faceBasis s else 0 :=
  Module.Basis.constr_basis _ _ _ _

theorem maskProjection_mem {G : SimpleGraph V} {D C B : Finset V} {k : ℕ} {u : E L V}
    (hu : u∈degreeSpace G D k) : maskProjection (L:=L) C B u∈faceSpan (maskFaces G D C B k) := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,rfl⟩ := hw
    rw [maskProjection_basis]
    split
    · exact basis_mem_faceSpan (Finset.mem_filter.mpr ⟨hs,by assumption⟩)
    · exact Submodule.zero_mem _
  | zero => simp
  | add z y _ _ hz hy => exact map_add (maskProjection C B) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (maskProjection C B) c z ▸ Submodule.smul_mem _ c hz

theorem maskProjection_contraction (a : V → L) (C B : Finset V) (ha : ∀ x∉C, a x=0)
    (u : E L V) : maskProjection C B (contraction a u) = contraction a (maskProjection C B u) := by
  have E : (maskProjection C B).comp (contraction a) =
      (contraction a).comp (maskProjection C B) := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,contraction_basis,map_sum,map_smul,maskProjection_basis]
    by_cases h : s \ C=B
    · rw [if_pos h,contraction_basis]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hic : i∈C
      · rw [Finset.erase_sdiff_comm,Finset.erase_eq_of_notMem
          (by simp [hic]),if_pos h]
      · simp [ha i hic]
    · rw [if_neg h,map_zero]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hic : i∈C
      · rw [Finset.erase_sdiff_comm,Finset.erase_eq_of_notMem
          (by simp [hic]),if_neg h,smul_zero]
      · simp [ha i hic]
  exact DFunLike.congr_fun E u

private noncomputable def maskSign (B s : Finset V) (h : Disjoint B s) : Lˣ :=
  let b : Set.powersetCard V B.card := Set.powersetCard.ofCard (s:=B) rfl
  let t : Set.powersetCard V s.card := Set.powersetCard.ofCard (s:=s) rfl
  Units.map (Int.castRingHom L).toMonoidHom (Set.powersetCard.permOfDisjoint (s:=b) (t:=t) h).sign

private theorem basis_mul_mask_eq (B s : Finset V) (h : Disjoint B s) :
    faceBasis (K:=L) B * faceBasis s = (↑(maskSign (L:=L) B s h) : L) • faceBasis (B∪s) := by
  let bs : Module.Basis V L (VertexSpace L V) := Finsupp.basisSingleOne
  let b : Set.powersetCard V B.card := Set.powersetCard.ofCard (s:=B) rfl
  let t : Set.powersetCard V s.card := Set.powersetCard.ofCard (s:=s) rfl
  have H := ExteriorAlgebra.basis_mul_of_disjoint bs b t h
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul L] at H
  have E : (Set.powersetCard.disjUnion (s:=b) (t:=t) h).val = B∪s :=
    Finset.disjUnion_eq_union B s h
  change faceBasis (K:=L) B * faceBasis s =
    (↑(maskSign (L:=L) B s h) : L) • faceBasis ((Set.powersetCard.disjUnion (s:=b) (t:=t) h).val) at H
  rwa [E] at H

noncomputable def wedgeMask (B : Finset V) : E L V →ₗ[L] E L V :=
  { toFun := fun u => faceBasis B * u
    map_add' := mul_add _
    map_smul' := fun c u => mul_smul_comm _ _ _ }

@[simp] theorem wedgeMask_apply (B : Finset V) (u : E L V) :
    wedgeMask B u = faceBasis B * u := rfl

private noncomputable def removeWedgeMask (B C : Finset V) (h : Disjoint B C) :
    E L V →ₗ[L] E L V :=
  faceBasis.constr L (fun s =>
    (↑((maskSign (L:=L) B (s∩C) (h.mono_right Finset.inter_subset_right))⁻¹) : L) • faceBasis (s∩C))

private theorem removeWedgeMask_wedgeMask_basis (B C s : Finset V) (h : Disjoint B C) (hs : s⊆C) :
    removeWedgeMask B C h (wedgeMask B (faceBasis (K:=L) s)) = faceBasis s := by
  have U : (B∪s)∩C=s := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨hxs,hxc⟩ => hxs.elim (fun hxb => (Finset.disjoint_left.mp h hxb hxc).elim) id,
      fun hx => ⟨Or.inr hx,hs hx⟩⟩
  have H : removeWedgeMask B C h (faceBasis (K:=L) (B∪s)) =
      (↑((maskSign (L:=L) B ((B∪s)∩C) (h.mono_right Finset.inter_subset_right))⁻¹) : L) •
        faceBasis ((B∪s)∩C) := Module.Basis.constr_basis _ _ _ _
  have E : (⟨(B∪s)∩C,Finset.inter_subset_right⟩ : {t : Finset V // t⊆C}) = ⟨s,hs⟩ :=
    Subtype.ext U
  have E' := congrArg (fun t : {t : Finset V // t⊆C} =>
    (↑((maskSign (L:=L) B t.1 (h.mono_right t.2))⁻¹) : L) • faceBasis (K:=L) t.1) E
  rw [wedgeMask_apply,basis_mul_mask_eq B s (h.mono_right hs),map_smul,H,E',smul_smul,← Units.val_mul,
    mul_inv_cancel,Units.val_one,one_smul]

theorem wedgeMask_injOn_degree {G : SimpleGraph V} {D B C : Finset V} (h : Disjoint B C) (k : ℕ) :
    Set.InjOn (wedgeMask (L:=L) B) (↑(degreeSpace (K:=L) G (maskedDomain G D C B) k) : Set (E L V)) := by
  have H (u : E L V) (hu : u∈degreeSpace G (maskedDomain G D C B) k) :
      removeWedgeMask B C h (wedgeMask B u)=u := by
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s,hs,rfl⟩ := hw
      exact removeWedgeMask_wedgeMask_basis B C s h
        (fun x hx => (mem_maskedDomain.mp ((mem_degreeFaces.mp hs).1 hx)).2.1)
    | zero => simp
    | add z y _ _ hz hy => simp only [map_add,hz,hy]
    | smul c z _ hz => simp only [map_smul,hz]
  intro u hu v hv e
  rw [← H u hu,← H v hv,e]

theorem wedgeMask_map_degree {G : SimpleGraph V} {D B C : Finset V}
    (hB : B⊆D) (hBC : Disjoint B C) (hBI : Independent G B) (k : ℕ) :
    (degreeSpace G (maskedDomain G D C B) k).map (wedgeMask (L:=L) B) =
      faceSpan (maskFaces G D C B (B.card+k)) := by
  classical
  rw [maskFaces_eq_image hB hBC hBI]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro u ⟨s,hs,rfl⟩
    change faceBasis (K:=L) B * faceBasis s∈faceSpan _
    rw [basis_mul_mask_eq B s (hBC.mono_right (fun x hx =>
      (mem_maskedDomain.mp ((mem_degreeFaces.mp hs).1 hx)).2.1))]
    exact Submodule.smul_mem _ _ (basis_mem_faceSpan (Finset.mem_image_of_mem _ hs))
  · apply Submodule.span_le.mpr
    rintro u ⟨s,hs,rfl⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (show s∈_ from hs)
    have h := hBC.mono_right (fun x hx =>
      (mem_maskedDomain.mp ((mem_degreeFaces.mp ht).1 hx)).2.1)
    let c := maskSign (L:=L) B t h
    refine ⟨(↑(c⁻¹) : L) • faceBasis t,Submodule.smul_mem _ _ (basis_mem_faceSpan ht),?_⟩
    rw [map_smul,show wedgeMask B (faceBasis (K:=L) t) = (c : L) • faceBasis (B∪t)
      from basis_mul_mask_eq B t h,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem contraction_wedgeMask (a : V → L) (B C : Finset V)
    (h : Disjoint B C) (ha : ∀ x∉C, a x=0) (u : E L V) :
    contraction a (wedgeMask B u) = ((-1 : L)^B.card) • wedgeMask B (contraction a u) := by
  simp only [wedgeMask_apply]
  have hc : contraction a (faceBasis B)=0 := by
    rw [contraction_basis]
    apply Finset.sum_eq_zero
    intro x hx
    simp [ha x (fun he => Finset.disjoint_left.mp h hx he)]
  rw [contraction_mul_faceBasis,hc,zero_mul,zero_add]

#print axioms wedgeMask_map_degree
#print axioms wedgeMask_injOn_degree
#print axioms contraction_wedgeMask
#print axioms maskFaces_eq_image
#print axioms maskProjection_contraction

end HTTrees.Exterior
