module

public import HTTrees.TreeJ7GraphPieces
public import HTTrees.TreeJ7FourCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

theorem j7_graph_cross_products {n k : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (v : Fin n)
    (a b b' : Fin n→ℚ) {U : Submodule ℚ (E ℚ (Fin n))}
    (hU : U≤degreeSpace G D (k+2)) (hUU : WedgeZero U U)
    (hEq : ∀ w, coordinate ℚ v w=0 → contraction b' w=contraction b w) :
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    WedgeZero (j7Slice X v b 0) (j7Slice W v b 3) ∧
    WedgeZero (j7Slice X v b 1) (j7Slice W v b 2) ∧
    WedgeZero (j7Slice X v b 2) (j7Slice W v b 1) ∧
    WedgeZero (j7Slice X v b 3) (j7Slice W v b 0) ∧
    WedgeZero (X.map (contraction b')) (j7Slice W v b 3) := by
  let X := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  have xg : X≤degreeSpace G D (k+1) :=
    (Submodule.map_mono hU).trans (contraction_map_degree_le G D a (k+1))
  have g : Homogeneous (k+1) X := homogeneous_mono (degreeSpace_homogeneous G D _) xg
  have hXW : WedgeZero X W := wedgeZero_contraction_left
    (homogeneous_mono (degreeSpace_homogeneous G D _) hU) hUU a
  have p : X.map (coordinate ℚ v)≤degreeSpace G (outsideClosed G D v) k := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
    exact coordinate_mem_outsideClosed G D v k (xg hz)
  have z : CycleSpace (coordinate ℚ v) X≤degreeSpace G (D.erase v) (k+1) := by
    intro w hw
    obtain ⟨hx,h0⟩ := mem_cycleSpace.mp hw
    exact degreeSpace_mem_erase_of_coordinate_zero G D v (k+1) (xg hx) h0
  obtain ⟨H0,H1,H2,H3⟩ := j7_cross_pairs g hXW v b
    (homogeneous_mono (degreeSpace_homogeneous G _ _) p)
    (homogeneous_mono (degreeSpace_homogeneous G _ _) z)
  exact ⟨H0,H1,H2,H3,j7_new_image_cross_deletion_kernel g hXW v b b' hEq⟩

#print axioms j7_graph_cross_products

end HTTrees.Exterior
