module

public import HTTrees.TreeSecondStartMoment
public import HTTrees.TreeInitialPairDyadicGrid
public import HTTrees.ExteriorSingleVertex
public import HTTrees.ExteriorAmbientSeriesCast

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

theorem dimensionNormalize_forestH {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (D : Finset V) (k : ℕ) :
    dimensionNormalize k (independenceSeries G D (X:ℤ⟦X⟧))=forestH G D (k:ℤ) := by
  rw [dimensionNormalize,forestH,scaleAt_nat,← ratSeries,ratSeries_independence]
  have E : ratioSubstQ (X : ℚ⟦X⟧)=ratio := PowerSeries.substAlgHom_X _
  simp only [independenceSeries,map_sum,map_pow,E]

theorem second_start_kernel_norm {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (a : Fin n → ℚ) (m : ℕ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D)) :
    (ExteriorAmbient.forestKernel G D a).normalization m=forestH G D ((m+1:ℕ):ℤ) := by
  let S := cycleSeries G D (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))
  rw [ExteriorAmbient.forestKernel_normalization,← dimensionNormalize_forestH,
    independenceSeries_mul_cycleSeries G D _ exa]
  change dimensionNormalize m S=dimensionNormalize (m+1) ((1+X)*S)
  rw [add_mul,one_mul,dimensionNormalize_add,dimensionNormalize_X_mul,dimensionNormalize_more_depth,
    pow_one,← add_mul,sub_add_cancel,one_mul]

theorem second_start_cut_polynomials :
    initialGridPoly 3 7=1-(1-X)^3 ∧ initialGridPoly 3 1=X^3 := by
  constructor <;> norm_num [initialGridPoly] <;> ring

/-- I2 in the common second kernel, from its dimension series and depth. -/
theorem second_start_cut {n r : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (K : ExteriorAmbient n) (hr : 62≤r) (hn : 2*r≤n)
    (norm : K.normalization (2*r-2)=forestH G D (2*r:ℤ))
    (dep : K.HasDepth (2*r-2))
    {U W : Submodule ℚ (E ℚ (Fin n))}
    (hU : U≤K.rational.piece (r-2))
    (hW : W≤K.rational.piece r) (wc : WedgeZero U W)
    (hm : IsAdmissible G D (2*r:ℤ)) (hG : G.IsAcyclic) :
    let H := forestH G D (2*r:ℤ)
    (Module.finrank ℚ U:ℚ)≤momentL G D r (X^2)-phi (r-2) (2*r-2) ((1-X)^3*H) ∨
    (Module.finrank ℚ W:ℚ)≤phi (r-3) (2*r-3) ((1-X)^2*H) := by
  let H := forestH G D (2*r:ℤ)
  have Dp : K.HasDepth (r-2+r) := by rw [show r-2+r=2*r-2 by omega]; exact dep
  obtain ⟨s,hs,us,ws⟩ := K.atomic_cross_cut K (p:=r-2) (q:=r) (by omega) (by omega) (by omega) Dp Dp hU hW wc
  rw [ExteriorAmbient.atomicCutMass,show r-2+r=2*r-2 by omega,norm] at us
  rw [ExteriorAmbient.atomicCutMass,show r+(r-2)=2*r-2 by omega,norm] at ws
  change _≤atomicQuotaMass H (r-2) r s at us
  change _≤atomicQuotaMass H r (r-2) (1-s) at ws
  have H0 : CoeffNN H := coeffNN_forestH hG hm
  have B : momentL G D r (X^2)=phi (r-2) (2*r-2) H := by
    rw [momentL_eq_phi]
    have R := phi_X_pow_mul (r-2) (2*r-2) 2 H
    rwa [show r-2+2=r by omega,show 2*r-2+2=2*r by omega] at R
  change _≤momentL G D r (X^2)-phi (r-2) (2*r-2) ((1-X)^3*H) ∨
    _≤phi (r-3) (2*r-3) ((1-X)^2*H)
  by_cases large : s≤7/8
  · left
    have I := us.trans ((atomicQuotaMass_mono H0 (r-2) r) large)
    have C := initial_grid_mass_eq_phi H 3 7 (K:=r-2) (B:=r) (by decide) (by omega) (by omega)
    rw [show ((7:ℕ):ℚ)/2^3=7/8 by norm_num] at C
    rw [C,second_start_cut_polynomials.1,
      show r-2+r=2*r-2 by omega,mul_sub,mul_one,phi_sub,mul_comm H,← B] at I
    exact I
  · right
    have I := ws.trans ((atomicQuotaMass_mono H0 r (r-2)) (show 1-s≤1/8 by linarith))
    have C := initial_grid_mass_eq_phi H 3 1 (K:=r) (B:=r-2) (by decide) (by omega) (by omega)
    rw [show ((1:ℕ):ℚ)/2^3=1/8 by norm_num] at C
    rw [C,
      second_start_cut_polynomials.2,show r+(r-2)=2*r-2 by omega,mul_comm H] at I
    have R := phi_X_pow_mul (r-3) (2*r-5) 3 H
    rw [show r-3+3=r by omega,show 2*r-5+3=2*r-2 by omega] at R
    rw [R] at I
    have B : phi (r-3) (2*r-3) ((1-X)^2*H)=phi (r-3) (2*r-5) H := by
      rw [← show 2*r-5+2=2*r-3 by omega,phi_qpow_cancel (r-3) (2*r-5) 2 (by omega)]
    rwa [B]

#print axioms second_start_cut

namespace ExteriorAmbient

/-- Scalar-compatible successive kernels; used for the common
ambient in the second contraction. -/
noncomputable def kernelAgain {n : ℕ} (K : ExteriorAmbient n) (b : Fin n → ℚ) : ExteriorAmbient n where
  rational := K.rational.kernel b
  extended := K.extended.kernel (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x))
  scalar := by
    intro k
    change scalarGroundSpan (CycleSpace (K.rational.contract b) (K.rational.piece k)) =
      CycleSpace (K.extended.contract (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x))) (K.extended.piece k)
    rw [K.rationalContract,K.extendedContract,
      scalarGroundSpan_cycleSpace _ _ (fun x => (exteriorScalarEmbed_contraction b x).symm),K.scalar]
  rationalContract := K.rationalContract
  extendedContract := K.extendedContract
  rationalGrade := fun k _ h => K.rationalGrade k _ (mem_cycleSpace.mp h).1
  extendedGrade := fun k _ h => K.extendedGrade k _ (mem_cycleSpace.mp h).1

theorem forestBicycle_normalization {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (a b : Fin n → ℚ) (m : ℕ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))) :
    ((forestKernel G D a).kernelAgain b).normalization m=forestH G D ((m+2:ℕ):ℤ) := by
  let L := CovectorField (Fin n)
  let A := (forestKernel G D a).kernelAgain b
  let S := bicycleSeries G D (fun x => algebraMap ℚ L (a x)) (fun x => algebraMap ℚ L (b x))
  change shiftedNormalized (covectorGradedFaces A.extended) m = _
  rw [covectorGradedFaces_normalized A.extended A.extendedContract A.extendedGrade]
  have C : gradedDimensionSeries A.extended=PowerSeries.map (Int.castRingHom ℚ) S := by
    dsimp only [S]
    ext k
    rw [gradedDimensionSeries,coeff_mk,coeff_map,bicycleSeries,coeff_mk]
    simp [A,kernelAgain,forestKernel,covectorForestKernel,GradedContractionSystem.kernel,forestGradedSystem,contractionLinear] <;> rfl
  rw [C,← dimensionNormalize_forestH]
  change dimensionNormalize m S=dimensionNormalize (m+2) (independenceSeries G D X)
  rw [independenceSeries_mul_bicycleSeries G D _ _ exa exb,pow_two,mul_assoc]
  have R (d : ℕ) (Q : ℤ⟦X⟧) : dimensionNormalize (d+1) ((1+X)*Q)=dimensionNormalize d Q := by
    rw [add_mul,one_mul,dimensionNormalize_add,dimensionNormalize_X_mul,dimensionNormalize_more_depth,
      pow_one,← add_mul,sub_add_cancel,one_mul]
  exact ((R (m+1) ((1+X)*S)).trans (R m S)).symm

end ExteriorAmbient

#print axioms ExteriorAmbient.forestBicycle_normalization

end HTTrees.Exterior
