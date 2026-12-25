module

public import HTTrees.ExteriorCrossParts
public import HTTrees.ExteriorProjection

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V K : Type*} [LinearOrder V] [Field K]

/-- Complementary coordinate sections, split again by gamma, still
have zero exterior product in all four pairings. -/
theorem j7_cross_pairs {X W : Submodule K (E K V)} {r r₁ r₀ : ℕ}
    (hX : Homogeneous r X) (hXW : WedgeZero X W) (v : V) (b : V→K)
    (hP : Homogeneous r₁ (X.map (coordinate K v)))
    (hA : Homogeneous r₀ (CycleSpace (coordinate K v) X)) :
    let P := X.map (coordinate K v)
    let A := CycleSpace (coordinate K v) X
    let Q := W.map (coordinate K v)
    let B := CycleSpace (coordinate K v) W
    WedgeZero (P.map (contraction b)) (CycleSpace (contraction b) B) ∧
    WedgeZero (CycleSpace (contraction b) P) (B.map (contraction b)) ∧
    WedgeZero (A.map (contraction b)) (CycleSpace (contraction b) Q) ∧
    WedgeZero (CycleSpace (contraction b) A) (Q.map (contraction b)) := by
  let c : V→K := fun w => if w=v then 1 else 0
  have E := wedgeZero_contraction_left hX hXW c
  have E' := wedgeZero_contraction_right hX hXW c
  change WedgeZero (X.map (coordinate K v)) (CycleSpace (coordinate K v) W) at E
  change WedgeZero (CycleSpace (coordinate K v) X) (W.map (coordinate K v)) at E'
  exact ⟨wedgeZero_contraction_left hP E b,wedgeZero_contraction_right hP E b,
    wedgeZero_contraction_left hA E' b,wedgeZero_contraction_right hA E' b⟩

/-- The enlarged new image crosses the twice-killed deletion section of W.
Agreement on ker(coord v), rather than a particular coefficient formula,
is enough. -/
theorem j7_new_image_cross_deletion_kernel {X W : Submodule K (E K V)} {r : ℕ}
    (hX : Homogeneous r X) (hXW : WedgeZero X W) (v : V) (b b' : V→K)
    (hEq : ∀ w, coordinate K v w=0 → contraction b' w=contraction b w) :
    WedgeZero (X.map (contraction b'))
      (CycleSpace (contraction b) (CycleSpace (coordinate K v) W)) := by
  apply wedgeZero_mono (wedgeZero_contraction_left hX hXW b') le_rfl
  intro w hw
  obtain ⟨hw, hzb⟩ := mem_cycleSpace.mp hw
  obtain ⟨hw, hzv⟩ := mem_cycleSpace.mp hw
  exact mem_cycleSpace.mpr ⟨hw,(hEq w hzv).trans hzb⟩

#print axioms j7_cross_pairs
#print axioms j7_new_image_cross_deletion_kernel

end HTTrees.Exterior
