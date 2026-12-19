module

public import HTTrees.ExteriorScalarExact

@[expose] public section

namespace HTTrees.Exterior

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [LinearOrder V]

private def pullbackScalar (W : Submodule L (E L V)) : Submodule K (E K V) where
  carrier := {x | exteriorScalarEmbed x∈W}
  zero_mem' := by
    change exteriorScalarEmbed (Q:=L) (0 : E K V) ∈ W
    rw [map_zero]
    exact W.zero_mem
  add_mem' hx hy := by
    change exteriorScalarEmbed (_+_)∈W
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro c x hx
    change exteriorScalarEmbed (c • x)∈W
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hx

private theorem scalarGroundSpan_le_iff (U : Submodule K (E K V)) (W : Submodule L (E L V)) :
    scalarGroundSpan U≤W ↔ U≤pullbackScalar W := by
  constructor
  · intro h x hx
    exact h (Submodule.subset_span ⟨x,hx,rfl⟩)
  · intro h
    apply Submodule.span_le.mpr
    rintro u ⟨x,hx,rfl⟩
    exact h hx

theorem scalarGroundSpan_iSup {I : Type*} (U : I → Submodule K (E K V)) :
    scalarGroundSpan (Q:=L) (⨆ i, U i) = ⨆ i, scalarGroundSpan (Q:=L) (U i) := by
  apply le_antisymm
  · rw [scalarGroundSpan_le_iff]
    exact iSup_le (fun i => (scalarGroundSpan_le_iff _ _).mp (le_iSup (fun j => scalarGroundSpan (Q:=L) (U j)) i))
  · exact iSup_le (fun i => scalarGroundSpan_mono (le_iSup U i))

theorem scalarGroundSpan_sup (U W : Submodule K (E K V)) :
    scalarGroundSpan (Q:=L) (U⊔W) = scalarGroundSpan (Q:=L) U⊔scalarGroundSpan (Q:=L) W := by
  apply le_antisymm
  · rw [scalarGroundSpan_le_iff]
    exact sup_le ((scalarGroundSpan_le_iff _ _).mp le_sup_left) ((scalarGroundSpan_le_iff _ _).mp le_sup_right)
  · exact sup_le (scalarGroundSpan_mono le_sup_left) (scalarGroundSpan_mono le_sup_right)

theorem exteriorScalarEmbed_contraction (a : V → K) (u : E K V) :
    exteriorScalarEmbed (Q:=L) (contraction a u) =
      contraction (fun x => algebraMap K L (a x)) (exteriorScalarEmbed (Q:=L) u) := by
  have E := show (exteriorScalarEmbed (K:=K) (Q:=L) (V:=V)).comp (contraction a) =
      (contraction (fun x => algebraMap K L (a x))).comp exteriorScalarEmbed from by
    apply (faceBasis (K:=K) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,exteriorScalarEmbed_basis,contraction_basis,map_sum,map_smulₛₗ,
      map_mul,map_pow,map_neg,map_one]
  exact DFunLike.congr_fun E u

section Tower

variable {Q : Type*} [Field Q] [Algebra K Q] [Algebra Q L] [IsScalarTower K Q L]

theorem exteriorScalarEmbed_trans (u : E K V) :
    exteriorScalarEmbed (Q:=L) (exteriorScalarEmbed (Q:=Q) u) = exteriorScalarEmbed (Q:=L) u := by
  letI : RingHomCompTriple (algebraMap K Q) (algebraMap Q L) (algebraMap K L) :=
    ⟨(IsScalarTower.algebraMap_eq K Q L).symm⟩
  have E : (exteriorScalarEmbed (K:=Q) (Q:=L) (V:=V)).comp
      (exteriorScalarEmbed (K:=K) (Q:=Q)) = exteriorScalarEmbed (K:=K) (Q:=L) := by
    apply (faceBasis (K:=K) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,exteriorScalarEmbed_basis]
  exact DFunLike.congr_fun E u

theorem scalarGroundSpan_trans (U : Submodule K (E K V)) :
    scalarGroundSpan (Q:=L) (scalarGroundSpan (Q:=Q) U) = scalarGroundSpan (Q:=L) U := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨x,hx,rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,hz,rfl⟩ := hy
      rw [exteriorScalarEmbed_trans]
      exact Submodule.subset_span ⟨z,hz,rfl⟩
    | zero => simp
    | add z y _ _ hz hy =>
      rw [map_add]
      exact Submodule.add_mem _ hz hy
    | smul c z _ hz =>
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ hz
  · apply Submodule.span_le.mpr
    rintro u ⟨x,hx,rfl⟩
    rw [← exteriorScalarEmbed_trans (Q:=Q)]
    exact Submodule.subset_span ⟨exteriorScalarEmbed x,Submodule.subset_span ⟨x,hx,rfl⟩,rfl⟩

end Tower

#print axioms scalarGroundSpan_trans
#print axioms scalarGroundSpan_iSup
#print axioms exteriorScalarEmbed_contraction

end HTTrees.Exterior
