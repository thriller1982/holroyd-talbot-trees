module

public import HTTrees.ShiftedRefinedNearCross
public import HTTrees.ExteriorAtomicTransitionCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem ExteriorAmbient.refined_atomic_near_cross_cut {n : ℕ} (A B : ExteriorAmbient n)
    {k b I J : ℕ} (hn : k+b+1≤n) (hI : I≤k+1) (hJ : J≤b+1)
    (hA : A.HasDepth (k+b+1)) (hB : B.HasDepth (k+b+1))
    (hA0 : (∅ : Finset ℕ)∈covectorGradedFaces A.extended)
    (hB0 : (∅ : Finset ℕ)∈covectorGradedFaces B.extended)
    {X Y : Submodule ℚ (E ℚ (Fin n))}
    (hX : X≤A.rational.piece (k+1)) (hY : Y≤B.rational.piece (b+1))
    (hXY : WedgeZero X Y)
    (hX0 : 0<I → 1≤coeff 1 (A.normalization (k+b+1)))
    (hY0 : 0<J → 1≤coeff 1 (B.normalization (k+b+1)))
    (hXm : ∀ i, i+1<I → coeff (i+1) (A.normalization (k+b+1))≤
      coeff (i+1+1) (A.normalization (k+b+1)))
    (hYm : ∀ i, i+1<J → coeff (i+1) (B.normalization (k+b+1))≤
      coeff (i+1+1) (B.normalization (k+b+1))) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      RefinedNearError (continuedBadCount (n:=k+b+1) k I s) (continuedBadCount (n:=k+b+1) b J (1-s))
        ((Module.finrank ℚ X : ℚ)-A.atomicCutMass (k+1) b s)
        ((Module.finrank ℚ Y : ℚ)-B.atomicCutMass (b+1) k (1-s)) := by
  have HE := covectorGradedFaces_eq_rational A.rational A.extended A.scalar
  have HF := covectorGradedFaces_eq_rational B.rational B.extended B.scalar
  obtain ⟨s,hs0,hs1,K⟩ := shifted_refined_nearCross hI hJ
    (HE.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction A.rational A.rationalContract))
    (HE.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend A.extended A.extendedContract A.extendedGrade hn hA)
    (HF.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction B.rational B.rationalContract))
    (HF.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend B.extended B.extendedContract B.extendedGrade hn hB)
    hA0 hB0 (HE.symm ▸ rationalGradedFaces_mono (hX.trans (le_iSup A.rational.piece (k+1))))
    (HF.symm ▸ rationalGradedFaces_mono (hY.trans (le_iSup B.rational.piece (b+1))))
    (rationalGradedFaces_shifted X) (rationalGradedFaces_shifted Y)
    (rationalGradedFaces_uniform (k+1) (fun x hx => A.rationalGrade _ x (hX hx)))
    (rationalGradedFaces_uniform (b+1) (fun y hy => B.rationalGrade _ y (hY hy)))
    (rationalGradedFaces_cross hXY) hX0 hY0 hXm hYm
  rw [rationalGradedFaces_card,rationalGradedFaces_card] at K
  exact ⟨s,hs0,hs1,by simpa only [ExteriorAmbient.atomicCutMass,normalization,
    show k+1+b=k+b+1 by omega,show b+1+k=k+b+1 by omega] using K⟩

#print axioms ExteriorAmbient.refined_atomic_near_cross_cut

end HTTrees.Exterior
