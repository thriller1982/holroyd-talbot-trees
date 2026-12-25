module

public import HTTrees.ExteriorTriangularSplit
public import HTTrees.ExteriorPartsRank

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [LinearOrder V]

theorem exterior_split_comp_finrank {A : Type*} [AddCommGroup A] [Module L A]
    (v : V) (f : A →ₗ[L] E L V) :
    Module.finrank L ((exteriorSplit v).comp f).range = Module.finrank L f.range := by
  let s := (exteriorSplit (L:=L) v).domRestrict f.range
  have Hs : Function.Injective s := fun x y h => Subtype.ext (exteriorSplit_injective v h)
  have E : s.range=((exteriorSplit v).comp f).range := by dsimp only [s]; rw [LinearMap.range_domRestrict,LinearMap.range_comp]
  rw [← E]
  exact (LinearEquiv.ofInjective s Hs).finrank_eq.symm

/-- The actual contraction rank is the triangular rank, not just
a bound for a projected subspace. -/
theorem exterior_contraction_triangular_rank [Fintype V] (F : Finset (Finset V)) (v : V) (a : V → L) :
    letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  let U0 := splitAbsent (L:=L) F v
    let U1 := splitPresent (L:=L) F v
    let X := U0.map (contraction a)
    let Y := U1.map (contraction a)
    let W := CycleSpace (contraction a) U1
    Module.finrank L ((faceSpan F).map (contraction a)) =
      Module.finrank L Y + Module.finrank L (X ⊔ W.map (a v • LinearMap.id) : Submodule L (E L V)) := by
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  let U0 := splitAbsent (L:=L) F v
  let U1 := splitPresent (L:=L) F v
  let e := (contraction a).domRestrict U0
  let d := -((contraction a).domRestrict U1)
  let c := a v • U1.subtype
  let f := (contraction a).comp (exteriorAssemble F v)
  letI : Module.Finite L U0 := Module.Finite.of_basis (faceSpanBasis (L:=L) (F.filter (v∉·)))
  letI : Module.Finite L U1 := Module.Finite.of_basis (faceSpanBasis (L:=L) (deletedFamily F v))
  have HE : e.range=U0.map (contraction a) := LinearMap.range_domRestrict _ _
  have HD : d.range=U1.map (contraction a) := by
    ext x
    change x∈(-((contraction a).domRestrict U1)).range ↔ _
    rw [← LinearMap.range_domRestrict]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨-y,by simpa using hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨-y,by simpa using hy⟩
  have HC : d.ker.map c=(CycleSpace (contraction a) U1).map (a v • LinearMap.id) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,⟨z.property,neg_eq_zero.mp hz⟩,rfl⟩
    · rintro ⟨z,⟨hU,hz⟩,rfl⟩
      exact ⟨⟨z,hU⟩,neg_eq_zero.mpr hz,rfl⟩
  have HT : (exteriorSplit v).comp f=triangularContraction e c d :=
    exterior_contraction_triangular F v a
  change _ = Module.finrank L (U1.map (contraction a))+
    Module.finrank L (U0.map (contraction a) ⊔ (CycleSpace (contraction a) U1).map (a v • LinearMap.id) : Submodule L (E L V))
  rw [← exteriorAssemble_range F v,← LinearMap.range_comp]
  change Module.finrank L f.range=_
  rw [← exterior_split_comp_finrank v f,HT,triangularContraction_rank,HE,HD,HC]

#print axioms exterior_contraction_triangular_rank

end HTTrees.Exterior
