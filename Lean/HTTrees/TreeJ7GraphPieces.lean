module

public import HTTrees.TreeJ7FirstProjection
public import HTTrees.TreeJ7OrdinaryAmbient
public import HTTrees.TreeJ7RankAccounting
public import HTTrees.TreeJ7CrossPairs

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

theorem j7_ambient_second_parts {n m : ℕ} (A : ExteriorAmbient n) (b : Fin n→ℚ)
    {U : Submodule ℚ (E ℚ (Fin n))} (hU : U≤A.rational.piece (m+1)) :
    U.map (contraction b)≤(A.kernelAgain b).rational.piece m ∧
      CycleSpace (contraction b) U≤(A.kernelAgain b).rational.piece (m+1) := by
  constructor
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
    change contraction b z∈CycleSpace (A.rational.contract b) (A.rational.piece m)
    rw [A.rationalContract]
    refine mem_cycleSpace.mpr ⟨?_,contraction_sq_eq_zero b z⟩
    simpa only [A.rationalContract] using A.rational.prev b m z (hU hz)
  · change CycleSpace (contraction b) U≤CycleSpace (A.rational.contract b) (A.rational.piece (m+1))
    rw [A.rationalContract]
    exact inf_le_inf hU le_rfl

/-- All J7 rank pieces land in the asserted ambient grades.
This uses global first exactness but does not require first exactness
on either local domain. -/
theorem j7_graph_piece_memberships {n k : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (v : Fin n)
    (a b b' : Fin n→ℚ) {U : Submodule ℚ (E ℚ (Fin n))}
    (hU : U≤degreeSpace G D (k+2)) (hk : 1≤k)
    (ex : ExactOn (contraction a) (forestSpan G D)) :
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let A := (ExteriorAmbient.forestImage G (outsideClosed G D v) a).kernelAgain b
    let B := (ExteriorAmbient.forestKernel G (D.erase v) a).kernelAgain b
    let C := (ExteriorAmbient.forestKernel G D a).kernelAgain b'
    j7Slice X v b 0≤A.rational.piece (k-1) ∧
    j7Slice X v b 1≤A.rational.piece k ∧
    j7Slice X v b 2≤B.rational.piece k ∧
    j7Slice X v b 3≤B.rational.piece (k+1) ∧
    j7Slice W v b 3≤B.rational.piece (k+2) ∧
    j7Slice W v b 2≤B.rational.piece (k+1) ∧
    j7Slice W v b 1≤A.rational.piece (k+1) ∧
    j7Slice W v b 0≤A.rational.piece k ∧
    X.map (contraction b')≤C.rational.piece k := by
  let X := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  let A₀ := ExteriorAmbient.forestImage G (outsideClosed G D v) a
  let B₀ := ExteriorAmbient.forestKernel G (D.erase v) a
  let C₀ := ExteriorAmbient.forestKernel G D a
  have xgl : X≤C₀.rational.piece (k+1) :=
    (Submodule.map_mono hU).trans (image_le_kernel
      (fun z hz=>contraction_mem_degreeSpace G D a (k+1) hz) (contraction_sq_eq_zero a))
  have JX : X.map (coordinate ℚ v)≤A₀.rational.piece k := by
    intro w hw
    obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_map.mp hw
    rw [coordinate_anticomm_contraction]
    exact Submodule.neg_mem _ (Submodule.mem_map.mpr ⟨_,coordinate_mem_outsideClosed G D v (k+1) (hU hz),rfl⟩)
  obtain ⟨_,WJ,XH,WH⟩ := j7_first_projected_membership a v k hU ex
  have JW : W.map (coordinate ℚ v)≤A₀.rational.piece (k+1) := WJ
  have HX : CycleSpace (coordinate ℚ v) X≤B₀.rational.piece (k+1) := XH
  have HW : CycleSpace (coordinate ℚ v) W≤B₀.rational.piece (k+2) := WH
  have Y := j7_ambient_second_parts A₀ b (m:=k-1)
    ((congrArg A₀.rational.piece (show k-1+1=k by omega)).symm ▸ JX)
  have Z := j7_ambient_second_parts A₀ b JW
  have M := j7_ambient_second_parts B₀ b HX
  have N := j7_ambient_second_parts B₀ b HW
  have L := j7_ambient_second_parts C₀ b' xgl
  rw [show k-1+1=k by omega] at Y
  exact ⟨Y.1,Y.2,M.1,M.2,N.2,N.1,Z.2,Z.1,L.1⟩

#print axioms j7_graph_piece_memberships

end HTTrees.Exterior
