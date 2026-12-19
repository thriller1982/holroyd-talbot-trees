module

public import HTTrees.ExteriorCrossParts
public import HTTrees.ExteriorAmbientSum
public import HTTrees.ExteriorPartsRank

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

theorem coordinate_degree_erase_eq_zero (G : SimpleGraph V) (D : Finset V) (u : V) (k : ℕ)
    {x : E L V} (hx : x∈degreeSpace G (D.erase u) k) : coordinate L u x=0 := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,rfl⟩ := hw
    have hu : u∉s := fun h => (Finset.mem_erase.mp ((mem_degreeFaces.mp hs).1 h)).1 rfl
    simp [hu]
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul c x _ hx => simp [hx]

theorem branch_piece_coord_kernel (G : SimpleGraph V) (D : Finset V) (u : V) (k : ℕ)
    (X : Submodule L (E L V)) :
    CycleSpace (coordinate L u) (X ⊓ degreeSpace G D k) =
      X ⊓ degreeSpace G (D.erase u) k := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨hx,hxD⟩,hxu⟩ := mem_cycleSpace.mp hx
    exact ⟨hx,degreeSpace_mem_erase_of_coordinate_zero G D u k hxD hxu⟩
  · rintro ⟨hx,hxD⟩
    exact mem_cycleSpace.mpr ⟨⟨hx,degreeSpace_mono G (Finset.erase_subset _ _) _ hxD⟩,
      coordinate_degree_erase_eq_zero G D u k hxD⟩

noncomputable def branchPiece (G : SimpleGraph V) (D : Finset V) (u : V) (k : ℕ)
    (X : Submodule L (E L V)) : Submodule L (E L V) :=
  (X ⊓ degreeSpace G D (k+1)).map (coordinate L u)

noncomputable def branchPieces (G : SimpleGraph V) (X : Submodule L (E L V)) (k : ℕ)
    (D : Finset V) : List V → List (Submodule L (E L V))
  | [] => []
  | u::l => branchPiece G D u k X :: branchPieces G X k (D.erase u) l

theorem branchPieces_rank_split [Fintype V] (G : SimpleGraph V) (X : Submodule L (E L V))
    (k : ℕ) (D : Finset V) (l : List V) :
    Module.finrank L ↥(X ⊓ degreeSpace G D (k+1)) =
      ((branchPieces G X k D l).map (fun S : Submodule L (E L V) => Module.finrank L ↥S)).sum +
        Module.finrank L ↥(X ⊓ degreeSpace G (D \ l.toFinset) (k+1)) := by
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  induction l generalizing D with
  | nil =>
    rw [show D \ ([] : List V).toFinset = D from Finset.sdiff_empty]
    simp [branchPieces]
  | cons u l ih =>
    have H := dimension_split (coordinate L u) (X ⊓ degreeSpace G D (k+1))
    rw [branch_piece_coord_kernel,ih (D.erase u)] at H
    have E : D.erase u \ l.toFinset = D \ (u::l).toFinset := by
      ext w
      simp [Finset.mem_erase,and_assoc,and_left_comm,and_comm]
    rw [E] at H
    simp only [branchPieces,List.map_cons,List.sum_cons,branchPiece]
    omega

theorem branchPiece_le_cycle (G : SimpleGraph V) (D : Finset V) (u : V) (k : ℕ)
    (X : Submodule L (E L V)) (a : V → L) (hX : X≤LinearMap.ker (contraction a)) :
    branchPiece G D u k X ≤ CycleSpace (contraction a) (degreeSpace G (outsideClosed G D u) k) := by
  rintro y ⟨x,⟨hx,hxD⟩,rfl⟩
  refine mem_cycleSpace.mpr ⟨coordinate_mem_outsideClosed G D u k hxD,?_⟩
  have E := coordinate_anticomm_contraction u a x
  have hax : contraction a x=0 := hX hx
  rwa [hax,map_zero,zero_eq_neg] at E

/-- If the retained prefix domain contains the support, dropping its first
present neighbor sends boundaries to boundaries in the corresponding branch. -/
theorem branchPiece_le_image_of_support (G : SimpleGraph V) {D H : Finset V} (hDH : D⊆H)
    (u : V) (k : ℕ) (X : Submodule L (E L V)) (a : V → L) (ha : ∀ x∉D, a x=0)
    (hX : X≤FirstImage (contraction a) (degreeSpace G H (k+2))) :
    branchPiece G D u k X ≤ FirstImage (contraction a) (degreeSpace G (outsideClosed G D u) (k+1)) := by
  rintro y ⟨x,⟨hx,hxD⟩,rfl⟩
  have hxI : x∈FirstImage (contraction a) (degreeSpace G D (k+2)) := by
    rw [← exterior_image_inf_kernel_of_support G hDH a ha]
    refine ⟨hX hx,mem_cycleSpace.mpr ⟨hxD,?_⟩⟩
    obtain ⟨z,hz,rfl⟩ := hX hx
    exact contraction_sq_eq_zero a z
  obtain ⟨p,hp,rfl⟩ := hxI
  refine ⟨-coordinate L u p,Submodule.neg_mem _ (coordinate_mem_outsideClosed G D u (k+1) hp),?_⟩
  rw [map_neg,coordinate_anticomm_contraction]

theorem branchPiece_wedgeZero (G : SimpleGraph V) (D : Finset V) (u : V) (k j : ℕ)
    {X V' : Submodule L (E L V)} (hXV : WedgeZero X V') (hV : V'≤degreeSpace G (D.erase u) j) :
    WedgeZero (branchPiece G D u k X) V' := by
  intro x hx y hy
  obtain ⟨z,⟨hz,hzD⟩,rfl⟩ := hx
  have H := degreeSpace_homogeneous G D (k+1) (fun x => if x=u then 1 else 0) z hzD y
  change coordinate L u (z*y)=coordinate L u z*y+((-1 : L)^(k+1)) • (z*coordinate L u y) at H
  rw [hXV z hz y hy,map_zero,coordinate_degree_erase_eq_zero G D u j (hV hy),
    mul_zero,smul_zero,add_zero] at H
  exact H.symm

#print axioms branchPieces_rank_split
#print axioms branchPiece_le_image_of_support
#print axioms branchPiece_wedgeZero

end HTTrees.Exterior
