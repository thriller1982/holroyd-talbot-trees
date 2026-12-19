module

public import HTTrees.ExteriorRankAtAddition
public import HTTrees.ExteriorScalarSup

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def scaleExterior (d : V → L) : E L V →ₗ[L] E L V :=
  faceBasis.constr L (fun A => (∏ x∈A,d x) • faceBasis A)

theorem scaleExterior_basis (d : V → L) (A : Finset V) :
    scaleExterior d (faceBasis A)=(∏ x∈A,d x) • faceBasis A := by
  exact Module.Basis.constr_basis _ _ _ _

theorem contraction_scaleExterior (d a : V → L) :
    (contraction a).comp (scaleExterior d) =
      (scaleExterior d).comp (contraction (fun x => a x*d x)) := by
  classical
  apply (faceBasis (K:=L) (V:=V)).ext
  intro A
  simp only [LinearMap.comp_apply,scaleExterior_basis,map_smul,contraction_basis,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have H := Finset.mul_prod_erase A d hx
  rw [← H,smul_smul,smul_smul]
  congr 1
  ring

theorem scaleExterior_injective (d : V → L) (hd : ∀ x,d x≠0) :
    Function.Injective (scaleExterior d) := by
  classical
  have E : (scaleExterior (fun x => (d x)⁻¹)).comp (scaleExterior d)=LinearMap.id := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro A
    simp only [LinearMap.comp_apply,scaleExterior_basis,map_smul,LinearMap.id_apply,smul_smul,← Finset.prod_mul_distrib]
    rw [show (∏ x∈A, d x*(d x)⁻¹)=1 from
      Finset.prod_eq_one (fun x _ => mul_inv_cancel₀ (hd x)),one_smul]
  intro x z h
  have H := congrArg (scaleExterior (fun x => (d x)⁻¹)) h
  change ((scaleExterior (fun x => (d x)⁻¹)).comp (scaleExterior d)) x =
    ((scaleExterior (fun x => (d x)⁻¹)).comp (scaleExterior d)) z at H
  rwa [E] at H

theorem scaleExterior_faceSpan (F : Finset (Finset V)) (d : V → L) (hd : ∀ x,d x≠0) :
    (faceSpan (K:=L) F).map (scaleExterior d)=faceSpan F := by
  apply le_antisymm
  · rw [faceSpan,Submodule.map_span,← Set.image_comp]
    apply Submodule.span_le.mpr
    rintro u ⟨A,hA,rfl⟩
    change scaleExterior d (faceBasis A)∈faceSpan F
    rw [scaleExterior_basis]
    exact Submodule.smul_mem _ _ (basis_mem_faceSpan hA)
  · apply Submodule.span_le.mpr
    rintro u ⟨A,hA,rfl⟩
    let c := ∏ x∈A,d x
    have hc : c≠0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hd x)
    refine Submodule.mem_map.mpr ⟨c⁻¹ • faceBasis A, Submodule.smul_mem _ _ (basis_mem_faceSpan hA),?_⟩
    rw [map_smul,scaleExterior_basis]
    change c⁻¹ • (c • faceBasis A)=faceBasis A
    rw [smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem contraction_rank_scaled_covector [Fintype V] (F : Finset (Finset V))
    (d a : V → L) (hd : ∀ x,d x≠0) :
    Module.finrank L ↥((faceSpan F).map (contraction a)) =
      Module.finrank L ↥((faceSpan F).map (contraction (fun x => a x*d x))) := by
  let U := faceSpan (K:=L) F
  let b := fun x => a x*d x
  change Module.finrank L ↥(U.map (contraction a))=Module.finrank L ↥(U.map (contraction b))
  calc
    _ = Module.finrank L ↥((U.map (scaleExterior d)).map (contraction a)) := by
      rw [scaleExterior_faceSpan F d hd]
    _ = Module.finrank L ↥((U.map (contraction b)).map (scaleExterior d)) := by
      rw [← Submodule.map_comp,contraction_scaleExterior,Submodule.map_comp]
    _ = _ := by
      rw [← LinearMap.range_domRestrict]
      exact (LinearEquiv.ofInjective ((scaleExterior d).domRestrict (U.map (contraction b)))
        ((scaleExterior_injective d hd).comp Subtype.val_injective)).finrank_eq.symm

theorem contraction_rank_same_support [Fintype V] (F : Finset (Finset V))
    (a b : V → L) (hs : ∀ x,a x=0 ↔ b x=0) :
    Module.finrank L ↥((faceSpan F).map (contraction a)) =
      Module.finrank L ↥((faceSpan F).map (contraction b)) := by
  classical
  let d x := if a x=0 then (1:L) else b x/a x
  have hd (x : V) : d x≠0 := by
    by_cases h : a x=0
    · simp [d,h]
    · have h' : b x≠0 := fun h' => h ((hs x).mpr h')
      simp [d,h,h']
  have E : (fun x => a x*d x)=b := by
    funext x
    by_cases h : a x=0
    · simp [d,h,(hs x).mp h]
    · rw [show d x=b x/a x by simp [d,h],mul_comm,div_mul_cancel₀ _ h]
  rw [← E]
  exact contraction_rank_scaled_covector F d a hd

#print axioms contraction_rank_same_support

end HTTrees.Exterior
