module

public import HTTrees.ExteriorRankAtAddition

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V K : Type*} [LinearOrder V] [Fintype V] [Field K]

theorem coordinate_map_contraction_map (S : Submodule K (E K V)) (v : V) (a : V→K) :
    (S.map (contraction a)).map (coordinate K v) =
      (S.map (coordinate K v)).map (contraction a) := by
  ext z
  constructor
  · intro hz
    obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := Submodule.mem_map.mp hz
    rw [coordinate_anticomm_contraction]
    exact Submodule.neg_mem _ (Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨u,hu,rfl⟩,rfl⟩)
  · intro hz
    obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := Submodule.mem_map.mp hz
    have H : coordinate K v (contraction a u)∈(S.map (contraction a)).map (coordinate K v) :=
      Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨u,hu,rfl⟩,rfl⟩
    rw [coordinate_anticomm_contraction] at H
    simpa only [neg_neg] using Submodule.neg_mem _ H

/-- J6: the old rank dominates the sum of the two section-image
ranks; the new rank is at most the link dimension plus the unchanged
deletion-image rank. This uses no direct-sum assumption on X. -/
theorem j7_jump_rank_bounds (X : Submodule K (E K V)) (v : V) (b b' : V→K)
    (hEq : ∀ w, coordinate K v w=0 → contraction b' w=contraction b w) :
    let P := X.map (coordinate K v)
    let A := CycleSpace (coordinate K v) X
    Module.finrank K (P.map (contraction b))+Module.finrank K (A.map (contraction b))
        ≤Module.finrank K (X.map (contraction b)) ∧
    Module.finrank K (X.map (contraction b'))≤Module.finrank K P+Module.finrank K (A.map (contraction b)) := by
  letI : Module.Finite K (E K V) := Module.Finite.of_basis faceBasis
  let P := X.map (coordinate K v)
  let A := CycleSpace (coordinate K v) X
  have E := dimension_split (coordinate K v) (X.map (contraction b))
  rw [coordinate_map_contraction_map] at E
  have ha : A.map (contraction b)≤CycleSpace (coordinate K v) (X.map (contraction b)) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨hz,hv⟩ := mem_cycleSpace.mp hz
    exact mem_cycleSpace.mpr ⟨Submodule.mem_map.mpr ⟨_,hz,rfl⟩,
      by rw [coordinate_anticomm_contraction,hv,map_zero,neg_zero]⟩
  have haE := Submodule.finrank_mono ha
  have E' := dimension_split (contraction b') X
  have EA := dimension_split (contraction b) A
  have EP := dimension_split (coordinate K v) X
  have hb : CycleSpace (contraction b) A≤CycleSpace (contraction b') X := by
    intro w hw
    obtain ⟨h0,h1⟩ := mem_cycleSpace.mp hw
    obtain ⟨hU,hv⟩ := mem_cycleSpace.mp h0
    exact mem_cycleSpace.mpr ⟨hU,(hEq w hv).trans h1⟩
  have hbE := Submodule.finrank_mono hb
  dsimp only [A,P] at *
  constructor <;> omega

/-- The sum of projected image and projected cycle dimensions is at most
the dimension of the original coordinate section. -/
theorem j7_jump_projected_degree (U : Submodule K (E K V)) (v : V) (a : V→K) :
    Module.finrank K ((U.map (contraction a)).map (coordinate K v))+
      Module.finrank K ((CycleSpace (contraction a) U).map (coordinate K v))≤
      Module.finrank K (U.map (coordinate K v)) := by
  letI : Module.Finite K (E K V) := Module.Finite.of_basis faceBasis
  rw [coordinate_map_contraction_map]
  have h : (CycleSpace (contraction a) U).map (coordinate K v)≤
      CycleSpace (contraction a) (U.map (coordinate K v)) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨hU,hza⟩ := mem_cycleSpace.mp hz
    refine mem_cycleSpace.mpr ⟨Submodule.mem_map.mpr ⟨_,hU,rfl⟩,?_⟩
    have E := coordinate_anticomm_contraction v a z
    rwa [hza,map_zero,eq_comm,neg_eq_zero] at E
  have E := dimension_split (contraction a) (U.map (coordinate K v))
  have R := Submodule.finrank_mono h
  omega

#print axioms j7_jump_rank_bounds
#print axioms j7_jump_projected_degree

end HTTrees.Exterior
