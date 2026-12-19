module

public import HTTrees.ForestRelativeDepth
public import HTTrees.SubquotientMap

@[expose] public section

namespace HTTrees.Exterior

open Cardinal ExactCover

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L]
  [LinearOrder V] [CharZero L]

abbrev ForestRelativePiece (G : SimpleGraph V) (J D : Finset V) (i : ℕ) :=
  GradedPiece (degreeSpace (K := L) G D i) (degreeSpace (K := L) G J i)

noncomputable def forestRelativeBoundary (G : SimpleGraph V) (J D : Finset V)
    (a : V → L) (i : ℕ) : ForestRelativePiece (L := L) G J D (i+1) →ₗ[L]
      ForestRelativePiece (L := L) G J D i :=
  inducedPieceMap (contraction a) (degreeSpace G D (i+1)) (degreeSpace G J (i+1))
    (degreeSpace G D i) (degreeSpace G J i)
    (fun _ hw => contraction_mem_degreeSpace G D a i hw)
    (fun _ hw => contraction_mem_degreeSpace G J a i hw)

theorem forestRelativeBoundary_square_zero (G : SimpleGraph V) (J D : Finset V)
    (a : V → L) (i : ℕ) :
    (forestRelativeBoundary G J D a i).comp (forestRelativeBoundary G J D a (i+1)) = 0 := by
  apply inducedPieceMap_square_zero
  exact contraction_sq_eq_zero a

theorem forestRelativeBoundary_anticomm (G : SimpleGraph V) (J D : Finset V)
    (a b : V → L) (i : ℕ) :
    (forestRelativeBoundary G J D a i).comp (forestRelativeBoundary G J D b (i+1)) =
      -((forestRelativeBoundary G J D b i).comp (forestRelativeBoundary G J D a (i+1))) := by
  apply inducedPieceMap_anticomm
  exact DFunLike.congr_fun (contraction_anticomm b a)

theorem forestRelativeBoundary_exact_succ {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) {J D A : Finset V} (hJD : J ⊆ D) (hDA : D ⊆ A) {m i : ℕ}
    (hJ : MinRankOn G J m) (hD : MinRankOn G D m)
    (htr : ((A.card-m+(i+1) : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (a '' (A : Set V)))) :
    ∀ x : ForestRelativePiece (L := L) G J D (i+1),
      forestRelativeBoundary G J D a i x = 0 →
      ∃ z, forestRelativeBoundary G J D a (i+1) z = x := by
  apply inducedPieceMap_exact
  intro x hx hbx
  apply forest_relative_exact_of_ambient_trdeg hG a hJD hDA hJ hD htr hx
  simpa using hbx

theorem forestRelativeBoundary_exact_zero {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) {J D : Finset V} {m : ℕ} (hD : MinRankOn G D m)
    (htr : ((D.card-m : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (a '' (D : Set V)))) :
    Function.Surjective (forestRelativeBoundary G J D a 0) := by
  intro x
  obtain ⟨y,rfl⟩ := (inside (degreeSpace (K := L) G D 0) (degreeSpace G J 0)).mkQ_surjective x
  obtain ⟨z,hz,hzy⟩ := forest_relative_exact_at_zero hG a J D hD htr y.property
  refine ⟨(inside (degreeSpace (K := L) G D 1) (degreeSpace G J 1)).mkQ ⟨z,hz⟩,?_⟩
  change (inside (degreeSpace (K := L) G D 0) (degreeSpace G J 0)).mkQ
    ⟨contraction a z,contraction_mem_degreeSpace G D a 0 hz⟩ = _
  symm
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hzy

#print axioms forestRelativeBoundary_exact_zero
#print axioms forestRelativeBoundary_exact_succ

end HTTrees.Exterior
