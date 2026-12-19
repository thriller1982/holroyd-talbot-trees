module

public import HTTrees.PencilTrdeg
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure


@[expose] public section

namespace HTTrees.Exterior

open Cardinal

universe u

variable {F K L : Type u} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

/-- Passing to a larger ground field cannot increase the number of
algebraically independent generators of a given coordinate field. -/
theorem trdeg_adjoin_le_of_base_tower (s : Set L) :
    Algebra.trdeg K (IntermediateField.adjoin K s) ≤
      Algebra.trdeg F (IntermediateField.adjoin F s) := by
  let C := IntermediateField.adjoin K s
  let S : Set C := {y | (y : L) ∈ s}
  have hS : C.val '' S = s := by
    ext x
    exact ⟨fun ⟨z,hz,hzx⟩ => hzx ▸ hz,
      fun hx => ⟨⟨x,IntermediateField.subset_adjoin _ _ hx⟩,hx,rfl⟩⟩
  have htop : IntermediateField.adjoin K S = ⊤ := by
    apply IntermediateField.map_injective C.val
    rw [IntermediateField.adjoin_map, hS, IntermediateField.map_top, IntermediateField.fieldRange_val]
  let : Algebra.IsAlgebraic (Algebra.adjoin K S) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,htop]
    infer_instance
  obtain ⟨T,hTS,ht⟩ := exists_isTranscendenceBasis_subset (R:=K) S
  let y (t : T) : L := (t.val : L)
  have hy : AlgebraicIndependent K y := ht.1.map' (f:=C.val) C.val.injective
  have hy' : AlgebraicIndependent F y := hy.restrictScalars (algebraMap F K).injective
  let B := IntermediateField.adjoin F s
  let y' (t : T) : B := ⟨y t,IntermediateField.subset_adjoin _ _ (hTS t.property)⟩
  have hyB : AlgebraicIndependent F y' := AlgebraicIndependent.of_comp B.val hy'
  change Algebra.trdeg K C ≤ Algebra.trdeg F B
  rw [← ht.cardinalMk_eq_trdeg]
  exact hyB.cardinalMk_le_trdeg

/-- A tuple indexed by a finite coordinate set has maximal
transcendence degree when its coordinates are independent. -/
theorem trdeg_adjoin_of_independent {I : Type u} (a : I → L)
    (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range a)) = #I := by
  apply le_antisymm (trdeg_adjoin_range_le a)
  let A := IntermediateField.adjoin F (Set.range a)
  let b (i : I) : A := ⟨a i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hb : AlgebraicIndependent F b := AlgebraicIndependent.of_comp A.val h
  exact hb.cardinalMk_le_trdeg

#print axioms trdeg_adjoin_le_of_base_tower
#print axioms trdeg_adjoin_of_independent

end HTTrees.Exterior
