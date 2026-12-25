module

public import HTTrees.ExteriorGradeProjection
public import HTTrees.ExteriorProjection
public import HTTrees.ExteriorHomology

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V K : Type*} [LinearOrder V] [Field K]

/-- At a second-covector jump, projection of a first-contraction
image is again a first-contraction image on the link. -/
theorem first_image_coordinate_le_link_image {G : SimpleGraph V} {D : Finset V}
    (a : V→K) (v : V) (m : ℕ) {X : Submodule K (E K V)}
    (hX : X≤(degreeSpace G D ((m+1)+1)).map (contraction a)) :
    X.map (coordinate K v)≤(degreeSpace G (outsideClosed G D v) (m+1)).map (contraction a) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp (hX hx)
  rw [coordinate_anticomm_contraction]
  exact Submodule.neg_mem _ (Submodule.mem_map.mpr ⟨_,coordinate_mem_outsideClosed G D v (m+1) hu,rfl⟩)

/-- The zero-coordinate part of any homogeneous alpha-closed
subspace lies in the alpha-kernel on the deleted graph. -/
theorem closed_coordinate_kernel_le_deletion_kernel {G : SimpleGraph V} {D : Finset V}
    (a : V→K) (v : V) (m : ℕ) {U : Submodule K (E K V)}
    (hU : U≤CycleSpace (contraction a) (degreeSpace G D m)) :
    CycleSpace (coordinate K v) U≤CycleSpace (contraction a) (degreeSpace G (D.erase v) m) := by
  intro z hz
  obtain ⟨h0,hv⟩ := mem_cycleSpace.mp hz
  obtain ⟨h1,ha⟩ := mem_cycleSpace.mp (hU h0)
  exact mem_cycleSpace.mpr ⟨degreeSpace_mem_erase_of_coordinate_zero G D v m h1 hv,ha⟩

/-- Assemble the four inclusions at the graph deletion/link split of J7.
Global first-differential exactness is only used for the projection of W;
no exactness on the projected graphs is required for these inclusions. -/
theorem j7_first_projected_membership [CharZero K] {G : SimpleGraph V} {D : Finset V}
    (a : V→K) (v : V) (m : ℕ) {U : Submodule K (E K V)}
    (hU : U≤degreeSpace G D ((m+1)+1)) (hExact : ExactOn (contraction a) (forestSpan G D)) :
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let J := outsideClosed G D v
    let H := D.erase v
    X.map (coordinate K v)≤(degreeSpace G J (m+1)).map (contraction a) ∧
    W.map (coordinate K v)≤(degreeSpace G J ((m+1)+1)).map (contraction a) ∧
    CycleSpace (coordinate K v) X≤CycleSpace (contraction a) (degreeSpace G H (m+1)) ∧
    CycleSpace (coordinate K v) W≤CycleSpace (contraction a) (degreeSpace G H ((m+1)+1)) := by
  let X := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  have hW : W≤CycleSpace (contraction a) (degreeSpace G D ((m+1)+1)) := inf_le_inf hU le_rfl
  have hW' : W≤(degreeSpace G D (((m+1)+1)+1)).map (contraction a) := by
    intro w hw
    obtain ⟨hwD,hwz⟩ := mem_cycleSpace.mp (hW hw)
    exact Submodule.mem_map.mpr (exact_at_degree_of_exact_forestSpan hExact hwD hwz)
  have hX : X≤CycleSpace (contraction a) (degreeSpace G D (m+1)) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    exact mem_cycleSpace.mpr ⟨contraction_mem_degreeSpace G D a (m+1) (hU hu),contraction_sq_eq_zero a u⟩
  exact ⟨first_image_coordinate_le_link_image a v m (Submodule.map_mono hU),
    first_image_coordinate_le_link_image a v (m+1) hW',
    closed_coordinate_kernel_le_deletion_kernel a v (m+1) hX,
    closed_coordinate_kernel_le_deletion_kernel a v ((m+1)+1) hW⟩

#print axioms j7_first_projected_membership

end HTTrees.Exterior
