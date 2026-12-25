module

public import HTTrees.ExteriorPairCover
public import HTTrees.ExteriorDegrees
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace HTTrees.Exterior

open ExactCover
open scoped BigOperators

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def projectDegree (L : Type*) [Field L] (r : ℕ) : E L V →ₗ[L] E L V :=
  faceBasis.constr L (fun s => if s.card = r then faceBasis s else 0)

@[simp] theorem projectDegree_basis (r : ℕ) (s : Finset V) :
    projectDegree L r (faceBasis s) = if s.card = r then faceBasis s else 0 := by
  unfold projectDegree
  rw [Module.Basis.constr_basis]

theorem projectDegree_mem (G : SimpleGraph V) (D : Finset V) (r : ℕ)
    {w : E L V} (hw : w ∈ forestSpan G D) :
    projectDegree L r w ∈ degreeSpace G D r := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [projectDegree_basis]
    split
    · exact basis_mem_faceSpan (mem_degreeFaces.mpr
        ⟨(mem_independentFaces.mp hs).1,(mem_independentFaces.mp hs).2,by assumption⟩)
    · exact Submodule.zero_mem _
  | zero => simp
  | add z y _ _ hz hy => exact map_add (projectDegree L r) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (projectDegree L r) c z ▸ Submodule.smul_mem _ c hz

theorem projectDegree_eq_self (G : SimpleGraph V) (D : Finset V) (r : ℕ)
    {w : E L V} (hw : w ∈ degreeSpace G D r) : projectDegree L r w = w := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [projectDegree_basis, ite_eq_left (mem_degreeFaces.mp hs).2.2]
  | zero => simp
  | add z y _ _ hz hy => simp [hz,hy]
  | smul c z _ hz => simp [hz]

theorem degreeSpace_le_forestSpan (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    (degreeSpace G D r : Submodule L (E L V)) ≤ forestSpan G D := by
  apply Submodule.span_mono
  rintro w ⟨s,hs,rfl⟩
  have H := mem_degreeFaces.mp hs
  exact ⟨s, mem_independentFaces.mpr ⟨H.1,H.2.1⟩, rfl⟩

/-- Degree projection commutes with contraction with the one-degree shift. -/
theorem projectDegree_contraction (a : V → L) (r : ℕ) (w : E L V) :
    projectDegree L r (contraction a w) = contraction a (projectDegree L (r+1) w) := by
  have h : (projectDegree L r).comp (contraction a) =
      (contraction a).comp (projectDegree L (r+1)) := by
    apply (faceBasis (K := L) (V := V)).ext
    intro s
    simp only [LinearMap.comp_apply, projectDegree_basis, contraction_basis, map_sum, map_smul]
    by_cases hc : s.card = r + 1
    · rw [ite_eq_left hc, contraction_basis]
      apply Finset.sum_congr rfl
      intro v hv
      have hh : (s.erase v).card = r := by rw [Finset.card_erase_of_mem hv,hc]; omega
      simp only [ite_eq_left hh]
    · rw [ite_eq_right hc, map_zero]
      apply Finset.sum_eq_zero
      intro v hv
      have hh : (s.erase v).card ≠ r := by
        have hpos := Finset.card_pos.mpr ⟨v,hv⟩
        rw [Finset.card_erase_of_mem hv]
        omega
      rw [ite_eq_right hh, smul_zero]
  exact DFunLike.congr_fun h w

theorem exact_at_degree_of_exact_forestSpan {G : SimpleGraph V} {D : Finset V}
    {a : V → L} (h : ExactOn (contraction a) (forestSpan G D)) {r : ℕ}
    {w : E L V} (hw : w ∈ degreeSpace G D r) (hz : contraction a w = 0) :
    ∃ z ∈ degreeSpace G D (r+1), contraction a z = w := by
  obtain ⟨z,hzF,hz'⟩ := h w (degreeSpace_le_forestSpan G D r hw) hz
  refine ⟨projectDegree L (r+1) z, projectDegree_mem G D _ hzF, ?_⟩
  rw [← projectDegree_contraction,hz',projectDegree_eq_self G D r hw]

theorem exact_at_degree_of_exact_second_forestSpan {G : SimpleGraph V} {D : Finset V}
    {a b : V → L} (h : ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)))
    {r : ℕ} {w : E L V} (hw : w ∈ degreeSpace G D r)
    (haz : contraction a w = 0) (hbz : contraction b w = 0) :
    ∃ z ∈ degreeSpace G D (r+1), contraction a z = 0 ∧ contraction b z = w := by
  obtain ⟨z,hz,hbz'⟩ := h w (mem_cycleSpace.mpr ⟨degreeSpace_le_forestSpan G D r hw,haz⟩) hbz
  obtain ⟨hzF,haz'⟩ := mem_cycleSpace.mp hz
  refine ⟨projectDegree L (r+1) z, projectDegree_mem G D _ hzF, ?_, ?_⟩
  · rw [← projectDegree_contraction, haz', map_zero]
  · rw [← projectDegree_contraction, hbz', projectDegree_eq_self G D r hw]

noncomputable def faceSpanBasis (S : Finset (Finset V)) :
    Module.Basis S L (faceSpan (K := L) S) := by
  let f : S → E L V := fun i => faceBasis i
  have hf : LinearIndependent L f := faceBasis.linearIndependent.comp _ Subtype.val_injective
  let b := Module.Basis.span hf
  have he : Submodule.span L (Set.range f) = faceSpan S := by
    congr 1
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩,fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩⟩
  exact b.map (LinearEquiv.ofEq _ _ he)

theorem finrank_degreeSpace (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    Module.finrank L (degreeSpace (K := L) G D r) = (degreeFaces G D r).card := by
  change Module.finrank L (faceSpan (K := L) (degreeFaces G D r)) = _
  rw [Module.finrank_eq_card_basis (faceSpanBasis (L := L) (degreeFaces G D r)), Fintype.card_coe]

#print axioms exact_at_degree_of_exact_second_forestSpan
#print axioms finrank_degreeSpace

end HTTrees.Exterior
