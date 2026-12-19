module

public import HTTrees.ExteriorMask

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V]

theorem maskSpan_le_degree (G : SimpleGraph V) (D C B : Finset V) (k : ℕ) :
    (faceSpan (K:=L) (maskFaces G D C B k)) ≤ degreeSpace G D k :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))

theorem wedgeMask_exact_at {G : SimpleGraph V} {D C B : Finset V} (hB : B⊆D)
    (hBC : Disjoint B C) (hBI : Independent G B) (a : V → L) (ha : ∀ x∉C, a x=0) (k : ℕ)
    (H : ∀ z∈degreeSpace G (maskedDomain G D C B) k, contraction a z=0 →
      IsDegreeBoundary G (maskedDomain G D C B) a k z)
    {w : E L V} (hw : w∈faceSpan (maskFaces G D C B (B.card+k))) (hc : contraction a w=0) :
    ∃ v∈faceSpan (maskFaces G D C B (B.card+(k+1))), contraction a v=w := by
  rw [← wedgeMask_map_degree hB hBC hBI] at hw ⊢
  obtain ⟨z,hz,rfl⟩ := hw
  rw [contraction_wedgeMask a B C hBC ha,smul_eq_zero] at hc
  have E := hc.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hz0 : contraction a z=0 := by
    cases k with
    | zero => exact contraction_degree_zero G _ _ hz
    | succ k =>
      apply wedgeMask_injOn_degree (G:=G) (D:=D) hBC k
        (contraction_mem_degreeSpace G _ a k hz) (Submodule.zero_mem _)
      rw [E,map_zero]
  obtain ⟨p,hp,hpc⟩ := H z hz hz0
  let c : L := (-1)^B.card
  have hcn : c≠0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨c⁻¹ • wedgeMask B p,Submodule.smul_mem _ _ ⟨p,hp,rfl⟩,?_⟩
  rw [map_smul,contraction_wedgeMask a B C hBC ha,hpc,← show c=(-1)^B.card from rfl,
    smul_smul,inv_mul_cancel₀ hcn,one_smul]

theorem maskProjection_sum (G : SimpleGraph V) (D C : Finset V)
    {k : ℕ} {u : E L V} (hu : u∈degreeSpace G D k) :
    (∑ B ∈ (D \ C).powerset, maskProjection (L:=L) C B u) = u := by
  classical
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,rfl⟩ := hw
    have H : s \ C∈(D \ C).powerset :=
      Finset.mem_powerset.mpr (fun x hx => Finset.mem_sdiff.mpr ⟨(mem_degreeFaces.mp hs).1 (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩)
    rw [Finset.sum_eq_single_of_mem (s \ C) H]
    · simp
    · intro B _ hB
      simp [Ne.symm hB]
  | zero => simp
  | add z y _ _ hz hy => simp only [map_add,Finset.sum_add_distrib,hz,hy]
  | smul c z _ hz => simp only [map_smul,← Finset.smul_sum,hz]

private theorem maskSpan_eq_bot_of_no_faces {G : SimpleGraph V} {D B C : Finset V} {k : ℕ}
    (h : ∀ s∈maskFaces G D C B k, False) :
    (faceSpan (K:=L) (maskFaces G D C B k)) = ⊥ := by
  have E : maskFaces G D C B k=∅ := Finset.eq_empty_iff_forall_notMem.2 h
  simp [E,faceSpan]

/-- A primitive on each outside mask can be summed into a global primitive. -/
theorem exterior_exact_at_of_mask_projections {G : SimpleGraph V} (D C : Finset V)
    (a : V → L) (k : ℕ) {w : E L V} (hw : w∈degreeSpace G D k)
    (H : ∀ B∈(D \ C).powerset, ∃ v∈degreeSpace G D (k+1),
      contraction a v=maskProjection C B w) : IsDegreeBoundary G D a k w := by
  classical
  let v (B : Finset V) := if h : B∈(D \ C).powerset then (H B h).choose else 0
  have hv (B : Finset V) (h : B∈(D \ C).powerset) :
      v B∈degreeSpace G D (k+1) ∧ contraction a (v B)=maskProjection C B w := by
    rw [show v B=(H B h).choose from dif_pos h]
    exact (H B h).choose_spec
  refine ⟨∑ B ∈ (D \ C).powerset, v B,Submodule.sum_mem _ (fun B hB => (hv B hB).1),?_⟩
  rw [map_sum,← maskProjection_sum G D C hw]
  exact Finset.sum_congr rfl (fun B hB => (hv B hB).2)

/-- Recover degree exactness from exactness on each admissible outside mask. -/
theorem exterior_exact_at_of_masks {G : SimpleGraph V} (D C : Finset V)
    (a : V → L) (ha : ∀ x∉C, a x=0) (k : ℕ)
    (H : ∀ B⊆D \ C, Independent G B → ∀ i, B.card+i=k →
      ∀ z∈degreeSpace G (maskedDomain G D C B) i, contraction a z=0 →
        IsDegreeBoundary G (maskedDomain G D C B) a i z)
    {w : E L V} (hw : w∈degreeSpace G D k) (hc : contraction a w=0) :
    IsDegreeBoundary G D a k w := by
  classical
  have E (B : Finset V) (hB : B∈(D \ C).powerset) :
      ∃ v∈degreeSpace G D (k+1), contraction a v=maskProjection C B w := by
    have hp := maskProjection_mem (C:=C) (B:=B) hw
    have hz : contraction a (maskProjection C B w)=0 := by
      rw [← maskProjection_contraction a C B ha,hc,map_zero]
    have hBD := Finset.mem_powerset.mp hB
    by_cases h : Independent G B ∧ B.card≤k
    · obtain ⟨hBI,hBk⟩ := h
      have hBC : Disjoint B C := Finset.disjoint_left.mpr
        (fun x hx hy => (Finset.mem_sdiff.mp (hBD hx)).2 hy)
      let i := k-B.card
      have hi : B.card+i=k := Nat.add_sub_of_le hBk
      have hm := wedgeMask_exact_at (hBD.trans Finset.sdiff_subset) hBC hBI a ha i
        (H B hBD hBI i hi) (hi.symm ▸ hp) hz
      obtain ⟨p,hp',hpc⟩ := hm
      exact ⟨p,maskSpan_le_degree G D C B _ (show p∈faceSpan (maskFaces G D C B (k+1))
        from by simpa only [← Nat.add_assoc,hi] using hp'),hpc⟩
    · have hnone : ∀ s∈maskFaces G D C B k, False := by
        intro s hs
        obtain ⟨_,hsI,hsk,hsB⟩ := mem_maskFaces.mp hs
        have hsub : B⊆s := hsB ▸ Finset.sdiff_subset
        exact h ⟨hsI.mono hsub,(Finset.card_le_card hsub).trans_eq hsk⟩
      rw [maskSpan_eq_bot_of_no_faces hnone,Submodule.mem_bot] at hp
      exact ⟨0,Submodule.zero_mem _,by rw [map_zero,hp]⟩
  exact exterior_exact_at_of_mask_projections D C a k hw E

#print axioms wedgeMask_exact_at
#print axioms exterior_exact_at_of_masks

end HTTrees.Exterior
