module

public import HTTrees.BicomplexElimination
public import HTTrees.ExteriorMaskExact
public import HTTrees.ExteriorPivotExtension

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def insideProj (C : Finset V) (i : ℕ) : E L V →ₗ[L] E L V :=
  faceBasis.constr L (fun s => if (s∩C).card=i then faceBasis s else 0)

@[simp] theorem insideProj_basis (C s : Finset V) (i : ℕ) :
    insideProj (L:=L) C i (faceBasis s) = if (s∩C).card=i then faceBasis s else 0 :=
  Module.Basis.constr_basis _ _ _ _

theorem insideProj_orthogonal (C : Finset V) (i j : ℕ) (u : E L V) :
    insideProj C i (insideProj C j u) = if i=j then insideProj C j u else 0 := by
  by_cases e : i=j
  · subst i
    rw [if_pos rfl]
    have H : (insideProj (L:=L) C j).comp (insideProj C j)=insideProj C j := by
      apply (faceBasis (K:=L) (V:=V)).ext
      intro s
      by_cases h : (s∩C).card=j <;> simp [h]
    exact DFunLike.congr_fun H u
  · rw [if_neg e]
    have H : (insideProj (L:=L) C i).comp (insideProj C j)=0 := by
      apply (faceBasis (K:=L) (V:=V)).ext
      intro s
      by_cases h : (s∩C).card=j <;> simp [h,Ne.symm e]
    exact DFunLike.congr_fun H u

theorem faceCoeff_insideProj (C : Finset V) (i : ℕ) (u : E L V) (s : Finset V) :
    faceCoeff (insideProj C i u) s = if (s∩C).card=i then faceCoeff u s else 0 := by
  classical
  by_cases h : (s∩C).card=i
  · have H : (faceCoeffMap (L:=L) s).comp (insideProj C i) = faceCoeffMap s := by
      apply (faceBasis (K:=L) (V:=V)).ext
      intro t
      by_cases ht : (t∩C).card=i
      · simp [ht,faceCoeff]
      · have hne : t≠s := fun e => ht (e.symm ▸ h)
        simp [ht,hne,faceCoeffMap,faceCoeff,Module.Basis.repr_self]
    rw [if_pos h]
    exact DFunLike.congr_fun H u
  · have H : (faceCoeffMap (L:=L) s).comp (insideProj C i) = 0 := by
      apply (faceBasis (K:=L) (V:=V)).ext
      intro t
      by_cases ht : (t∩C).card=i
      · have hne : t≠s := fun e => h (e ▸ ht)
        simp [ht,hne,faceCoeffMap,faceCoeff,Module.Basis.repr_self]
      · simp [ht,faceCoeff]
    rw [if_neg h]
    exact DFunLike.congr_fun H u

theorem insideProj_detects (C : Finset V) (u : E L V)
    (H : ∀ i, insideProj C i u=0) : u=0 := by
  apply (faceBasis (K:=L) (V:=V)).repr.injective
  ext s
  change faceCoeff u s=faceCoeff 0 s
  have E := congrArg (fun w => faceCoeff w s) (H (s∩C).card)
  rwa [faceCoeff_insideProj,if_pos rfl] at E

theorem insideProj_eq_zero_of_card_lt (C : Finset V) {i : ℕ} (hi : C.card < i) (u : E L V) :
    insideProj C i u=0 := by
  have E : insideProj (L:=L) C i=0 := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    have H := Finset.card_le_card (show s∩C ⊆ C from Finset.inter_subset_right)
    simp [show (s∩C).card≠i by omega]
  exact DFunLike.congr_fun E u

theorem insideProj_degreeSpace (C : Finset V) (G : SimpleGraph V) (D : Finset V) (k i : ℕ)
    {u : E L V} (hu : u∈degreeSpace G D k) : insideProj C i u∈degreeSpace G D k := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,rfl⟩ := hw
    rw [insideProj_basis]
    split
    · exact basis_mem_faceSpan hs
    · exact Submodule.zero_mem _
  | zero => simp
  | add z y _ _ hz hy => exact map_add (insideProj C i) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (insideProj C i) c z ▸ Submodule.smul_mem _ c hz

theorem insideProj_contraction (a : V → L) (C : Finset V) (ha : ∀ x∉C, a x=0)
    (i : ℕ) (u : E L V) : insideProj C i (contraction a u) = contraction a (insideProj C (i+1) u) := by
  have E : (insideProj C i).comp (contraction a) = (contraction a).comp (insideProj C (i+1)) := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,contraction_basis,map_sum,map_smul,insideProj_basis]
    by_cases h : (s∩C).card=i+1
    · rw [if_pos h,contraction_basis]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hc : x∈C
      · have H := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hx,hc⟩)
        rw [Finset.erase_inter,if_pos (show ((s∩C).erase x).card=i by omega)]
      · simp [ha x hc]
    · rw [if_neg h,map_zero]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hc : x∈C
      · have H := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hx,hc⟩)
        rw [Finset.erase_inter,if_neg (show ((s∩C).erase x).card≠i by omega),smul_zero]
      · simp [ha x hc]
  exact DFunLike.congr_fun E u

theorem insideProj_zero_contraction (a : V → L) (C : Finset V) (ha : ∀ x∉C, a x=0) (u : E L V) :
    contraction a (insideProj C 0 u)=0 := by
  have E : (contraction a).comp (insideProj C 0)=0 := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,insideProj_basis,LinearMap.zero_apply]
    by_cases h : (s∩C).card=0
    · rw [if_pos h,contraction_basis]
      apply Finset.sum_eq_zero
      intro x hx
      have hxc : x∉C := fun hc => Finset.notMem_empty x
        ((Finset.card_eq_zero.mp h) ▸ Finset.mem_inter.mpr ⟨hx,hc⟩)
      simp [ha x hxc]
    · rw [if_neg h,map_zero]
  exact DFunLike.congr_fun E u

theorem insideProj_external_contraction (b : V → L) (C : Finset V) (hb : ∀ x∈C, b x=0)
    (i : ℕ) (u : E L V) : insideProj C i (contraction b u) = contraction b (insideProj C i u) := by
  have E : (insideProj C i).comp (contraction b) = (contraction b).comp (insideProj C i) := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,contraction_basis,map_sum,map_smul,insideProj_basis]
    by_cases h : (s∩C).card=i
    · rw [if_pos h,contraction_basis]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hc : x∈C
      · simp [hb x hc]
      · rw [Finset.erase_inter,Finset.erase_eq_of_notMem
          (by simp [hc]),if_pos h]
    · rw [if_neg h,map_zero]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hc : x∈C
      · simp [hb x hc]
      · rw [Finset.erase_inter,Finset.erase_eq_of_notMem
          (by simp [hc]),if_neg h,smul_zero]
  exact DFunLike.congr_fun E u

noncomputable def exteriorInsideGrading (C : Finset V) (a b : V → L)
    (ha : ∀ x∉C, a x=0) (hb : ∀ x∈C, b x=0) :
    InsideGrading (contraction a) (contraction b) where
  proj := insideProj C
  orthogonal := insideProj_orthogonal C
  detects := insideProj_detects C
  inside := insideProj_contraction a C ha
  insideZero := insideProj_zero_contraction a C ha
  outside := insideProj_external_contraction b C hb

#print axioms exteriorInsideGrading

end HTTrees.Exterior
