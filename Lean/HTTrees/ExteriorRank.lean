module

public import HTTrees.ExteriorGradeProjection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace HTTrees.ExactCover

variable {L M : Type*} [Field L] [AddCommGroup M] [Module L M]

/-- Rank-nullity between two adjacent degrees of an exact contraction.
Here A is the higher degree, and B the lower one. -/
theorem finrank_add_of_exact {d : M →ₗ[L] M} {A B : Submodule L M}
    [Module.Finite L A] (hd : ∀ x ∈ A, d x ∈ CycleSpace d B)
    (hex : ∀ x ∈ CycleSpace d B, ∃ y ∈ A, d y = x) :
    Module.finrank L A =
      Module.finrank L (CycleSpace d A) + Module.finrank L (CycleSpace d B) := by
  let f : A →ₗ[L] CycleSpace d B := (d.domRestrict A).codRestrict _ (fun x => hd x x.property)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,hy'⟩ := hex x x.property
    exact ⟨⟨y,hy⟩, Subtype.ext hy'⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  have he : LinearMap.ker f = (CycleSpace d A).comap A.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, mem_cycleSpace, Submodule.subtype_apply]
    exact ⟨fun h => ⟨x.property, congrArg Subtype.val h⟩,fun h => Subtype.ext h.2⟩
  rw [he, (Submodule.comapSubtypeEquivOfLe (p := CycleSpace d A) (q := A) inf_le_left).finrank_eq] at hr
  omega

end HTTrees.ExactCover

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable instance degreeSpace_finite (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    Module.Finite L (degreeSpace (K := L) G D r) := by
  unfold degreeSpace
  exact Module.Finite.of_basis (faceSpanBasis (degreeFaces G D r))

omit [CharZero L] in
noncomputable instance degreeCycleSpace_finite (G : SimpleGraph V) (D : Finset V)
    (a : V → L) (r : ℕ) :
    Module.Finite L (CycleSpace (contraction a) (degreeSpace G D r)) := by
  have h : CycleSpace (contraction a) (degreeSpace G D r) ≤ degreeSpace G D r := inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

omit [CharZero L] in
theorem degreeZero_cycleSpace (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    CycleSpace (contraction a) (degreeSpace G D 0) = degreeSpace G D 0 := by
  ext w
  exact mem_cycleSpace.trans ⟨fun h => h.1,fun h => ⟨h,contraction_degree_zero G D a h⟩⟩

theorem degree_cycle_finrank (G : SimpleGraph V) (D : Finset V) (a : V → L)
    (h : ExactOn (contraction a) (forestSpan G D)) (r : ℕ) :
    (degreeFaces G D (r+1)).card =
      Module.finrank L (CycleSpace (contraction a) (degreeSpace G D (r+1))) +
      Module.finrank L (CycleSpace (contraction a) (degreeSpace G D r)) := by
  rw [← finrank_degreeSpace (L := L)]
  apply finrank_add_of_exact
  · intro w hw
    exact mem_cycleSpace.mpr ⟨contraction_mem_degreeSpace G D a r hw,contraction_sq_eq_zero a w⟩
  · intro w hw
    obtain ⟨hw,hz⟩ := mem_cycleSpace.mp hw
    exact exact_at_degree_of_exact_forestSpan h hw hz

theorem degree_bicycle_finrank (G : SimpleGraph V) (D : Finset V) (a b : V → L)
    (h : ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D))) (r : ℕ) :
    Module.finrank L (CycleSpace (contraction a) (degreeSpace G D (r+1))) =
      Module.finrank L (CycleSpace (contraction b) (CycleSpace (contraction a) (degreeSpace G D (r+1)))) +
      Module.finrank L (CycleSpace (contraction b) (CycleSpace (contraction a) (degreeSpace G D r))) := by
  apply finrank_add_of_exact
  · intro w hw
    obtain ⟨hw,ha⟩ := mem_cycleSpace.mp hw
    have H := DFunLike.congr_fun (contraction_anticomm b a) w
    have H' : contraction a (contraction b w) = 0 := by
      change contraction a (contraction b w) = -(contraction b (contraction a w)) at H
      simp only [ha,map_zero,neg_zero] at H
      exact H
    exact mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr
      ⟨contraction_mem_degreeSpace G D b r hw,H'⟩,contraction_sq_eq_zero b w⟩
  · intro w hw
    obtain ⟨hw,hb⟩ := mem_cycleSpace.mp hw
    obtain ⟨hw,ha⟩ := mem_cycleSpace.mp hw
    obtain ⟨z,hz,haz,hbz⟩ := exact_at_degree_of_exact_second_forestSpan h hw ha hb
    exact ⟨z,mem_cycleSpace.mpr ⟨hz,haz⟩,hbz⟩

#print axioms degree_bicycle_finrank

end HTTrees.Exterior
