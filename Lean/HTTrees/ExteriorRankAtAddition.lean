module

public import HTTrees.ExteriorTriangularRanks
public import HTTrees.ForestPencil

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

universe u

variable {L V : Type u} [Field L] [LinearOrder V]

theorem exteriorAssemble_injective (F : Finset (Finset V)) (v : V) :
    Function.Injective (exteriorAssemble (L:=L) F v) := by
  rintro ⟨x₀,x₁⟩ ⟨y₀,y₁⟩ hh
  change x₀.val+insertOperator L v x₁.val=y₀.val+insertOperator L v y₁.val at hh
  have E0 := congrArg (dropContaining L v) hh
  have E1 := congrArg (coordinate L v) hh
  have hx0 := coordinate_eq_zero_of_absent x₀.property
  have hy0 := coordinate_eq_zero_of_absent y₀.property
  have hx1 := coordinate_eq_zero_of_present x₁.property
  have hy1 := coordinate_eq_zero_of_present y₁.property
  have hix : coordinate L v (insertOperator L v x₁.val)=x₁.val := by
    simpa only [hx1,map_zero,add_zero] using coordinate_insert v x₁.val
  have hiy : coordinate L v (insertOperator L v y₁.val)=y₁.val := by
    simpa only [hy1,map_zero,add_zero] using coordinate_insert v y₁.val
  simp only [map_add,dropContaining_insertOperator,add_zero,
    dropContaining_eq_of_coordinate_eq_zero v hx0,dropContaining_eq_of_coordinate_eq_zero v hy0] at E0
  simp only [map_add,hx0,hy0,hix,hiy,zero_add] at E1
  exact Prod.ext (Subtype.ext E0) (Subtype.ext E1)

theorem exterior_family_card_split (F : Finset (Finset V)) (v : V) :
    F.card=Module.finrank L (splitAbsent (L:=L) F v)+Module.finrank L (splitPresent (L:=L) F v) := by
  letI : Module.Finite L (splitAbsent (L:=L) F v) := Module.Finite.of_basis (faceSpanBasis (F.filter (v∉·)))
  letI : Module.Finite L (splitPresent (L:=L) F v) := Module.Finite.of_basis (faceSpanBasis (deletedFamily F v))
  have H := (LinearEquiv.ofInjective _ (exteriorAssemble_injective (L:=L) F v)).finrank_eq
  rw [exteriorAssemble_range,Module.finrank_eq_card_basis (faceSpanBasis (L:=L) F),Fintype.card_coe] at H
  rw [← H,Module.finrank_prod]

set_option maxHeartbeats 1000000 in
theorem contraction_add_coordinate (a : V → L) (v : V) :
    contraction (fun w => a w+if w=v then 1 else 0)=contraction a+coordinate L v := by
  simpa only [one_mul,one_smul,coordinate] using
    (contraction_pencil_eq (fun w : V => if w=v then (1 : L) else 0) a (1 : L))

set_option maxHeartbeats 1000000 in
/-- Dimension equations (T3) after adjoining a coordinate to the support.
Lk is the link subspace lifted into the common exterior ambient space. -/
theorem exterior_rank_at_addition [Fintype V] (F : Finset (Finset V)) (v : V) (a : V → L)
    (hv : a v=0) (Lk : Submodule L (E L V))
    (hV : CycleSpace (contraction a) (splitPresent F v)≤Lk) :
    let U0 := splitAbsent F v
    let U1 := splitPresent F v
    let X := U0.map (contraction a)
    let X0 := X ⊓ Lk
    let V0 := CycleSpace (contraction a) U1
    let y := Module.finrank L (U1.map (contraction a))
    let w := Module.finrank L (CycleSpace (contraction a) U0)
    let x0 := Module.finrank L X0
    let x1 := Module.finrank L X-x0
    let v' := Module.finrank L V0
    let u' := Module.finrank L (X0 ⊔ V0 : Submodule L (E L V))
    let i' := Module.finrank L (X0 ⊓ V0 : Submodule L (E L V))
    F.card=y+w+x1+x0+v' ∧ x0+v'=u'+i' ∧
    Module.finrank L ((faceSpan F).map (contraction a))=y+x1+x0 ∧
    Module.finrank L ((faceSpan F).map (coordinate L v))=y+v' ∧
    Module.finrank L ((faceSpan F).map (contraction (fun z => a z+if z=v then 1 else 0)))=y+x1+u' := by
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  let U0 := splitAbsent (L:=L) F v
  let U1 := splitPresent (L:=L) F v
  let X := U0.map (contraction a)
  let Y := U1.map (contraction a)
  let W := CycleSpace (contraction a) U0
  let V0 := CycleSpace (contraction a) U1
  let b : V → L := fun z => a z+if z=v then 1 else 0
  have hb : b v=1 := by simp [b,hv]
  have HE (U : Submodule L (E L V)) (h : ∀ x∈U, coordinate L v x=0) :
      U.map (contraction b)=U.map (contraction a) ∧ CycleSpace (contraction b) U=CycleSpace (contraction a) U := by
    have Eq (x : E L V) (hx : x∈U) : contraction b x=contraction a x := by
      dsimp only [b]
      rw [contraction_add_coordinate,LinearMap.add_apply,h x hx,add_zero]
    constructor
    · ext x
      simp only [Submodule.mem_map]
      exact ⟨fun ⟨z,hz,hz'⟩ => ⟨z,hz,(Eq z hz).symm.trans hz'⟩,
        fun ⟨z,hz,hz'⟩ => ⟨z,hz,(Eq z hz).trans hz'⟩⟩
    · ext x
      simp only [mem_cycleSpace]
      exact ⟨fun ⟨hx,hp⟩ => ⟨hx,(Eq x hx).symm.trans hp⟩,
        fun ⟨hx,hp⟩ => ⟨hx,(Eq x hx).trans hp⟩⟩
  have HA := exterior_contraction_triangular_rank F v a
  dsimp only at HA
  rw [hv,zero_smul,Submodule.map_zero,sup_bot_eq] at HA
  have HB := exterior_contraction_triangular_rank F v b
  dsimp only at HB
  rw [hb,one_smul,Submodule.map_id] at HB
  have E0 := HE U0 fun _ h => coordinate_eq_zero_of_absent h
  have E1 := HE U1 fun _ h => coordinate_eq_zero_of_present h
  change Module.finrank L ((faceSpan F).map (contraction b)) =
    Module.finrank L (U1.map (contraction b))+
    Module.finrank L (U0.map (contraction b) ⊔ CycleSpace (contraction b) U1 : Submodule L (E L V)) at HB
  rw [E0.1,E1.1,E1.2] at HB
  have HC := exterior_family_card_split (L:=L) F v
  have HD := dimension_split (contraction a) U0
  have HH := dimension_split (contraction a) U1
  have HF : Module.finrank L ((faceSpan F).map (coordinate L v))=Module.finrank L U1 := by
    rw [coordinate_map_faceSpan]
    rfl
  have HI := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ Lk) V0
  have Hmono := Submodule.finrank_mono (inf_le_left : X ⊓ Lk≤X)
  have Hcut := finrank_sup_cut (X:=X) (V:=V0) hV
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ Module.finrank L ((faceSpan F).map (contraction b))=_
  dsimp only [U0,U1,X,Y,W,V0] at HI Hmono Hcut HD HH HF E0 E1 HB
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

#print axioms exterior_family_card_split
#print axioms exterior_rank_at_addition

end HTTrees.Exterior
