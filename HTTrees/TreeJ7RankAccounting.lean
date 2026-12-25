module

public import HTTrees.TreeJ7JumpRanks

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V K : Type*} [LinearOrder V] [Fintype V] [Field K]

noncomputable def j7Slice (X : Submodule K (E K V)) (v : V) (b : V→K) (j : Fin 4) :
    Submodule K (E K V) :=
  ![(X.map (coordinate K v)).map (contraction b),
    CycleSpace (contraction b) (X.map (coordinate K v)),
    (CycleSpace (coordinate K v) X).map (contraction b),
    CycleSpace (contraction b) (CycleSpace (coordinate K v) X)] j

noncomputable def j7Dim (X : Submodule K (E K V)) (v : V) (b : V→K) (j : Fin 4) : ℕ :=
  Module.finrank K (j7Slice X v b j)

theorem j7_slice_dimension (X : Submodule K (E K V)) (v : V) (b : V→K) :
    j7Dim X v b 0+j7Dim X v b 1=Module.finrank K (X.map (coordinate K v)) ∧
    j7Dim X v b 2+j7Dim X v b 3=Module.finrank K (CycleSpace (coordinate K v) X) ∧
    j7Dim X v b 0+j7Dim X v b 1+j7Dim X v b 2+j7Dim X v b 3=Module.finrank K X := by
  letI : Module.Finite K (E K V) := Module.Finite.of_basis faceBasis
  have E := (dimension_split (contraction b) (X.map (coordinate K v))).symm
  have H := (dimension_split (contraction b) (CycleSpace (coordinate K v) X)).symm
  have Q := dimension_split (coordinate K v) X
  change j7Dim X v b 0+j7Dim X v b 1=_ at E
  change j7Dim X v b 2+j7Dim X v b 3=_ at H
  exact ⟨E,H,by omega⟩

/-- All rank identities and inequalities used by J6. The W entries
are reversed, to be in the same complementary order as the cuts. -/
theorem j7_rank_accounting (U : Submodule K (E K V)) (v : V) (a b b' : V→K)
    (hEq : ∀ w, coordinate K v w=0 → contraction b' w=contraction b w) :
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let x := j7Dim X v b
    let w : Fin 4→ℕ := fun j=>j7Dim W v b j.rev
    x 0+x 1+x 2+x 3=Module.finrank K X ∧
    x 0+x 1+x 2+x 3+w 0+w 1+w 2+w 3=Module.finrank K U ∧
    x 0+x 2≤Module.finrank K (X.map (contraction b)) ∧
    Module.finrank K (X.map (contraction b'))≤x 0+x 1+x 2 ∧
    x 0+x 1+w 2+w 3≤Module.finrank K (U.map (coordinate K v)) := by
  letI : Module.Finite K (E K V) := Module.Finite.of_basis faceBasis
  let X := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  let x := j7Dim X v b
  let w : Fin 4→ℕ := fun j=>j7Dim W v b j.rev
  obtain ⟨E,H,Q⟩ := j7_slice_dimension X v b
  change x 0+x 1=_ at E
  change x 2+x 3=_ at H
  change x 0+x 1+x 2+x 3=_ at Q
  obtain ⟨E',H',Q'⟩ := j7_slice_dimension W v b
  change w 3+w 2=_ at E'
  change w 3+w 2+w 1+w 0=_ at Q'
  have Htot := dimension_split (contraction a) U
  change _=Module.finrank K X+Module.finrank K W at Htot
  obtain ⟨old,new⟩ := j7_jump_rank_bounds X v b b' hEq
  change x 0+x 2≤_ at old
  change _≤Module.finrank K (X.map (coordinate K v))+x 2 at new
  have deg := j7_jump_projected_degree U v a
  change Module.finrank K (X.map (coordinate K v))+Module.finrank K (W.map (coordinate K v))≤_ at deg
  change x 0+x 1+x 2+x 3=Module.finrank K X ∧
    x 0+x 1+x 2+x 3+w 0+w 1+w 2+w 3=Module.finrank K U ∧
    x 0+x 2≤Module.finrank K (X.map (contraction b)) ∧
    Module.finrank K (X.map (contraction b'))≤x 0+x 1+x 2 ∧
    x 0+x 1+w 2+w 3≤Module.finrank K (U.map (coordinate K v))
  exact ⟨Q,by omega,old,by omega,by omega⟩

#print axioms j7_rank_accounting

end HTTrees.Exterior
