module

public import HTTrees.TreeSecondStartDepth
public import HTTrees.ExteriorAtomicTransitionCuts
public import HTTrees.CentralQuotaError

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

variable {n : ℕ}

theorem exact_degree_image_eq_kernel {L : Type*} [Field L] [CharZero L]
    {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {a : Fin n→L}
    (hex : ExactOn (contraction a) (forestSpan G D)) (j : ℕ) :
    (degreeSpace G D (j+1)).map (contraction a) =
      CycleSpace (contraction a) (degreeSpace G D j) := by
  apply le_antisymm
  · exact image_le_kernel (fun _ hz => contraction_mem_degreeSpace G D a j hz)
      (contraction_sq_eq_zero a)
  · intro w hw
    obtain ⟨z,hz,E⟩ := exact_at_degree_of_exact_forestSpan hex
      (mem_cycleSpace.mp hw).1 (mem_cycleSpace.mp hw).2
    exact Submodule.mem_map.mpr ⟨z,hz,E⟩

theorem imageSeries_eq_cycleSeries_of_exact {L : Type*} [Field L] [CharZero L]
    {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {a : Fin n→L}
    (hex : ExactOn (contraction a) (forestSpan G D)) :
    imageSeries G D a=cycleSeries G D a := by
  ext j
  simp only [imageSeries,cycleSeries,coeff_mk]
  exact congrArg (fun S : Submodule L (E L (Fin n)) => (Module.finrank L S : ℤ))
    (exact_degree_image_eq_kernel hex j)

theorem ExteriorAmbient.forestImage_normalization_of_exact
    (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (a : Fin n→ℚ) (m : ℕ)
    (hex : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G D)) :
    (forestImage G D a).normalization m=forestH G D ((m+1:ℕ):ℤ) := by
  rw [forestImage_normalization,imageSeries_eq_cycleSeries_of_exact hex,
    ← forestKernel_normalization,second_start_kernel_norm G D a m hex]

theorem ExteriorAmbient.forestImage_depth_of_exact {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {d : ℕ} (hm : MinRankOn G D d) (hd : d≤n) (a : Fin n→ℚ)
    (hex : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G D)) :
    (forestImage G D a).HasDepth (d-1) := by
  have K := forestKernel_depth_of_exact hG hd hm a hex
  have E (j : ℕ) : (forestImage G D a).extended.piece j = (forestKernel G D a).extended.piece j :=
    exact_degree_image_eq_kernel hex j
  intro b j hj ht w hw
  change w ∈ CycleSpace (contraction b) ((forestImage G D a).extended.piece j) at hw
  rw [E j] at hw
  obtain ⟨z,hz,hzb⟩ := K b j hj ht w hw
  exact ⟨z,(E (j+1)).symm ▸ hz,hzb⟩

theorem forest_j2_cutError_bound {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D E : Finset (Fin n)} {r p q : ℕ}
    (hr : 62≤r) (hm : IsAdmissible G D (2*r:ℤ)) (hn : 4*r≤D.card)
    (hpq : p+q=2*r-2) (a : Fin n→ℚ)
    (hex : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G E)) :
    (ExteriorAmbient.forestKernel G E a).cutError p q ≤
      (2/1000000)*momentL G D r X := by
  rw [ExteriorAmbient.cutError,hpq,second_start_kernel_norm _ _ _ _ hex]
  have C : coeff 0 (forestH G E ((2*r-2+1:ℕ):ℤ)) = 1 := by
    exact forestH_coeff_zero_nat G E _
  rw [C,one_mul]
  have H := forest_centralCost_cubic_error hG D hr hm hn
  have M : ((2*r-2).choose p:ℚ)≤((2*r-2).choose (r-1):ℚ) := by
    have H := Nat.choose_le_middle p (2*r-2)
    rw [show (2*r-2)/2=r-1 by omega] at H
    exact_mod_cast H
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have Z : 0≤((2*r-2).choose (r-1):ℚ) := by positivity
  have L : (1:ℚ)≤(2/1000000)*3*(r:ℚ)^3 := by
    have W : (62:ℚ)^3≤(r:ℚ)^3 := pow_le_pow_left₀ (by norm_num) R _
    nlinarith only [W]
  have P := mul_le_mul_of_nonneg_right L Z
  have Q := mul_le_mul_of_nonneg_left H.le (by norm_num : (0:ℚ)≤2/1000000)
  nlinarith only [M,P,Q]

#print axioms ExteriorAmbient.forestImage_depth_of_exact
#print axioms forest_j2_cutError_bound

end HTTrees.Exterior
