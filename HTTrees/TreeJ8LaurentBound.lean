module

public import HTTrees.TreeJ8ForestMixture
public import HTTrees.ExteriorAtomicFirstMass

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries

theorem shifted_zero_present_pattern (F : Finset (Finset ℕ)) (r : ℕ) :
    (shiftedPattern F 0 r ∅).filter (fun A => 0∈A) = shiftedPattern F 1 r {0} := by
  ext A
  have E : (A∩({0}:Finset ℕ)={0}) ↔ 0∈A := by
    constructor
    · intro h
      exact (Finset.mem_inter.mp (h.symm ▸ Finset.mem_singleton_self 0)).1
    · intro h
      ext x
      simp [h]
  simp [shiftedPattern]

/-- Average degree of the first vertex of the shifted ambient family.
This controls the isolated Laurent term at the full cut. -/
theorem forest_first_pivotal_average {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} (hm : MinRankOn G D (2*r)) (hr : 1≤r) :
    (r:ℚ)*momentL G D r 1 ≤ (n:ℚ)*momentL G D r X := by
  have B : MinRankOn G D (r+r) := by simpa only [two_mul] using hm
  let F := genericForestFaceFamily G D
  have hF (A : Finset ℕ) (hA : A∈F) : A⊆Finset.range n := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hA
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr i.isLt
  have H := shifted_first_available_at_least_average
    (genericForestFaceFamily_shifted G D) (q:=0) (k:=r) hF
  rw [shifted_zero_present_pattern] at H
  have Hq : (r:ℚ)*((shiftedPattern F 0 r ∅).card : ℚ) ≤
      (n:ℚ)*((shiftedPattern F 1 r {0}).card : ℚ) := by exact_mod_cast H
  have E := genericForestFaceFamily_pattern_count hG D B (q:=0) (S:=∅)
    (Finset.empty_subset _) (by simp) (by simp)
  have E' := genericForestFaceFamily_pattern_count hG D B (q:=1) (S:={0})
    (by simp) (by simpa using hr) (by simp)
  change ((shiftedPattern F 0 r ∅).card : ℚ) = _ at E
  change ((shiftedPattern F 1 r {0}).card : ℚ) = _ at E'
  rw [E,E'] at Hq
  simp only [Finset.card_empty,Finset.card_singleton,Nat.sub_zero,Nat.sub_self,
    ← two_mul,quotaWeight] at Hq
  have Xp := phi_X_mul (r-1) (r-1+r) (forestH G D (2*r:ℤ))
  rw [show r-1+1=r by omega,show r-1+r+1=2*r by omega] at Xp
  push_cast at Hq
  simpa only [momentL_eq_phi,one_mul,Xp] using Hq

theorem forest_laurent_bound_five {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} (hm : MinRankOn G D (2*r)) (hr : 1≤r)
    (hP : 0≤momentL G D r X) (hn : (n:ℚ)≤5*r) :
    momentL G D r 1 ≤ 5*momentL G D r X := by
  have R : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  apply le_of_mul_le_mul_left _ R
  have H := (forest_first_pivotal_average hG hm hr).trans (mul_le_mul_of_nonneg_right hn hP)
  linarith only [H]

#print axioms forest_laurent_bound_five

end HTTrees.Exterior
