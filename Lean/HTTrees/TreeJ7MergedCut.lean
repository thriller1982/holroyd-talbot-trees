module

public import HTTrees.ExteriorAtomicTransitionCuts

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

/-- J7's distinguished first cut simultaneously controls the local
projected image and the enlarged global image. The complementary
deletion capacity is charged at most one central error. -/
theorem j7_merged_first_cut {n k : ℕ} (hk : 2≤k) (hn : 2*k+1≤n)
    (A B C : ExteriorAmbient n)
    (hA : A.HasDepth (2*k+1)) (hB : B.HasDepth (2*k+1)) (hC : C.HasDepth (2*k+1))
    {X W New : Submodule ℚ (E ℚ (Fin n))}
    (hx : X≤A.rational.piece (k-1)) (hw : W≤B.rational.piece (k+2))
    (hnew : New≤C.rational.piece k) (hXW : WedgeZero X W) (hNW : WedgeZero New W) :
    ∃ s : ℚ, (0≤s ∧ s≤1) ∧
      (Module.finrank ℚ X:ℚ)≤A.atomicCutMass (k-1) (k+2) s ∧
      (Module.finrank ℚ New:ℚ)≤C.atomicCutMass k (k+1) s + C.cutError k (k+1) ∧
      (Module.finrank ℚ W:ℚ)≤B.atomicCutMass (k+2) (k-1) (1-s) + B.cutError (k+2) (k-1) := by
  have E : k-1+(k+2)=2*k+1 := by omega
  have F : k+(k+2)-1=2*k+1 := by omega
  have E' : k+2+(k-1)=2*k+1 := by omega
  have F' : k+(k+1)=2*k+1 := by omega
  obtain ⟨s,hs,S,WS⟩ := A.atomic_cross_cut B (by omega : 0<k-1) (by omega : 0<k+2)
    (E.symm ▸ hn) (E.symm ▸ hA) (E.symm ▸ hB) hx hw hXW
  obtain ⟨t,t0,t1,T,WT⟩ := C.atomic_near_cross_cut B (by omega : 0<k) (by omega : 0<k+2)
    (F.symm ▸ hn) (F.symm ▸ hC) (F.symm ▸ hB) hnew hw hNW
  rw [show k+2-1=k+1 by omega] at T
  have hEA := A.atomicCutMass_mono (p:=k-1) (q:=k+2) (E.symm ▸ hn) (E.symm ▸ hA)
  have hEC := C.atomicCutMass_mono (p:=k) (q:=k+1) (F'.symm ▸ hn) (F'.symm ▸ hC)
  have eB := B.cutError_nonneg (p:=k+2) (q:=k-1) (E'.symm ▸ hn) (E'.symm ▸ hB)
  refine ⟨max s t,⟨hs.bounds.1.trans (le_max_left _ _),max_le hs.bounds.2 t1⟩,
    S.trans (hEA (le_max_left _ _)),T.trans (add_le_add_left (hEC (le_max_right _ _)) _),?_⟩
  rcases le_total s t with H|H
  · simpa only [max_eq_right H] using WT
  · rw [max_eq_left H]
    exact WS.trans (le_add_of_nonneg_right eB)

#print axioms j7_merged_first_cut

end HTTrees.Exterior
