module

public import HTTrees.ExteriorHomologyDepthSystem
public import HTTrees.ExteriorAmbientSeriesCast
public import HTTrees.ForestRelativeCoefficients

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped PowerSeries

universe u

variable {L V : Type u} [Field L] [LinearOrder V]

noncomputable def forestGradeHomologyEquiv [CharZero L] (G : SimpleGraph V) (D : Finset V)
    (a : V → L) (i : ℕ) :
    HomologyAt (contraction a) (degreeSpace G D i) (degreeSpace G D (i+1)) ≃ₗ[L]
      forestHomologyPiece G D a i := by
  let S := degreeSpace (K:=L) G D i
  let T := degreeSpace (K:=L) G D (i+1)
  let b := contraction a
  let C := CycleSpace b S
  let f : C →ₗ[L] forestTotalCycles G D a :=
    Submodule.inclusion (inf_le_inf_right _ (degreeSpace_le_forestSpan G D i))
  let p := (forestHomologyMk G D a).comp f
  let q : C →ₗ[L] forestHomologyPiece G D a i :=
    p.codRestrict _ (fun x => Submodule.mem_map.mpr ⟨f x,(mem_cycleSpace.mp x.property).1,rfl⟩)
  have K (x : C) : q x=0 ↔ x∈Boundaries b S T := by
    rw [← Subtype.coe_inj (b := (0 : forestHomologyPiece G D a i))] 
    change forestHomologyMk G D a (f x)=0 ↔ _
    change Submodule.Quotient.mk (p := inside (forestTotalCycles G D a) (forestTotalBoundaries G D a)) (f x)=0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change (x : E L V)∈forestTotalBoundaries G D a ↔ _
    constructor
    · exact fun h => forestTotalBoundary_in_degree D a i (mem_cycleSpace.mp x.property).1 h
    · exact fun h => (Submodule.map_mono (degreeSpace_le_forestSpan G D (i+1))) h
  let Q := (Boundaries b S T).liftQ q (fun x hx => LinearMap.mem_ker.mpr ((K x).2 hx))
  apply LinearEquiv.ofBijective Q
  constructor
  · apply (injective_iff_map_eq_zero Q).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (Boundaries b S T).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((K y).1 hx)
  · intro x
    obtain ⟨z,hz,hzx⟩ := Submodule.mem_map.mp x.property
    let y : C := ⟨z,mem_cycleSpace.mpr ⟨hz,(mem_cycleSpace.mp z.property).2⟩⟩
    exact ⟨(Boundaries b S T).mkQ y,Subtype.ext hzx⟩

theorem forestHomologyPiece_finrank [CharZero L] (G : SimpleGraph V) (D : Finset V)
    (a : V → L) (i : ℕ) :
    Module.finrank L (forestHomologyPiece G D a i) =
      Module.finrank L (HomologyAt (contraction a) (degreeSpace G D i) (degreeSpace G D (i+1))) :=
  (forestGradeHomologyEquiv G D a i).finrank_eq.symm

#print axioms forestHomologyPiece_finrank


open ForestAnalytic

theorem ratioSubstQ_coeff_congr_prefix (j : ℕ) {P Q : ℚ⟦X⟧}
    (h : ∀ i ≤ j, coeff i P = coeff i Q) :
    coeff j (ratioSubstQ P) = coeff j (ratioSubstQ Q) := by
  let hs : HasSubst ratio := HasSubst.of_constantCoeff_zero' (by simp [ratio])
  simp only [ratioSubstQ,PowerSeries.coe_substAlgHom hs]
  rw [coeff_subst' hs,coeff_subst' hs]
  apply finsum_congr
  intro i
  by_cases hi : i ≤ j
  · rw [h i hi]
  · have H : coeff j (ratio^i)=0 := by
      rw [ratio,mul_pow,coeff_X_pow_mul',ite_eq_right hi]
    rw [H,smul_zero,smul_zero]

theorem dimensionNormalize_coeff_prefix (P : ℤ⟦X⟧) (m j : ℕ) :
    coeff j (dimensionNormalize m P) =
      (coeff j ((1-X)^m * ∑ i ∈ Finset.range (j+1), C (coeff i P)*ratioSeries^i) : ℤ) := by
  let T : ℚ⟦X⟧ := ∑ i ∈ Finset.range (j+1), C ((coeff i P : ℤ) : ℚ)*X^i
  have E (i : ℕ) (hi : i ≤ j) : coeff i T = coeff i (PowerSeries.map (Int.castRingHom ℚ) P) := by
    rw [coeff_map]
    have hm : i ∈ Finset.range (j+1) := Finset.mem_range.mpr (by omega)
    simp only [T,map_sum,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,hm,ite_eq_left,Int.coe_castRingHom]
  have H : coeff j (dimensionNormalize m P) = coeff j ((1-X)^m * ratioSubstQ T) := by
    rw [dimensionNormalize,coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ratioSubstQ_coeff_congr_prefix p.2 (fun i hi => (E i (by have := Finset.mem_antidiagonal.mp hp; omega)).symm)]
  rw [H,← Int.coe_castRingHom,← coeff_map]
  simp only [T,map_sum,map_mul,map_pow,map_one,map_sub,PowerSeries.map_X,PowerSeries.map_C,map_ratioSeries_rat]
  have HX : ratioSubstQ (X : ℚ⟦X⟧) = ratio := PowerSeries.substAlgHom_X _
  have HC (c : ℚ) : ratioSubstQ (C c) = C c := ratioSubstQ.commutes c
  simp only [HX,HC,Int.coe_castRingHom]

theorem forestHomology_normalized_coeff {G : SimpleGraph V} [Fintype V] (D : Finset V)
    (a : V → CovectorField V) (m j : ℕ) :
    coeff j (dimensionNormalize m (homologySeries G D a)) =
      (coeff j ((1-X)^m * (forestHomologySystem G D a).dimensionPrefix j) : ℤ) := by
  rw [dimensionNormalize_coeff_prefix]
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [homologySeries,coeff_mk]
  change C ((Module.finrank (CovectorField V) (HomologyAt (contraction a) (degreeSpace G D i)
    (degreeSpace G D (i+1))) : ℕ) : ℤ) * ratioSeries^i =
    C ((Module.finrank (CovectorField V) (forestHomologyPiece G D a i) : ℕ) : ℤ) * ratioSeries^i
  rw [forestHomologyPiece_finrank G D a i]

theorem forestHomology_normalized_prefix_nonneg [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D C A : Finset V} (hDA : D⊆A) {d j : ℕ} (hm : MinRankOn G D d) (hd : d≤A.card)
    (hC : Independent G C) (a : V → CovectorField V) (ha : ∀ x∉C, a x=0)
    (hn : ∀ x∈D∩C, a x≠0) (hj : j≤d) :
    0 ≤ coeff j (dimensionNormalize d (homologySeries G D a)) := by
  rw [forestHomology_normalized_coeff]
  let : Module.Finite (CovectorField V) (E (CovectorField V) V) := Module.Finite.of_basis faceBasis
  cases j with
  | zero =>
    simp [GradedContractionSystem.dimensionPrefix,coeff_zero_eq_constantCoeff]
  | succ j =>
    exact_mod_cast (forestHomologySystem G D a).genericKernels_coeff_nonneg A hd
      (forestHomologySystem_depth_of_independent_support (F:=covectorGround V 0)
        hG hDA hm hC a ha hn) hj (Nat.succ_pos j)

#print axioms forestHomology_normalized_prefix_nonneg

end HTTrees.Exterior
