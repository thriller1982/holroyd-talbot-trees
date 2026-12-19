module

public import HTTrees.ExteriorPivots
public import HTTrees.ExteriorProjection

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {L V : Type*} [Field L] [LinearOrder V] [Fintype V]

theorem faceCoeff_coordinate_of_notMem (x : V) (u : E L V) {t : Finset V} (ht : x ∉ t) :
    faceCoeff (coordinate L x u) t =
      faceCoeff u (insert x t) * (-1) ^ position (insert x t) x := by
  classical
  have H := congrArg ((faceCoeffMap t).comp (coordinate L x))
    ((faceBasis (K := L)).sum_repr u)
  have he : (∑ s : Finset V, faceCoeff u s * faceCoeff (coordinate L x (faceBasis s)) t) =
      faceCoeff (coordinate L x u) t := by
    simpa only [map_sum,map_smul,LinearMap.comp_apply,faceCoeffMap_apply,smul_eq_mul,faceCoeff] using H
  rw [← he, Finset.sum_eq_single (insert x t)]
  · simp [coordinate_basis, Finset.erase_insert ht, faceCoeff]
  · intro s _ hns
    by_cases h : x ∈ s
    · have hne : t ≠ s.erase x := by
        intro e
        exact hns ((Finset.insert_erase h).symm.trans (congrArg (insert x) e.symm))
      simp [coordinate_basis,h,faceCoeff,hne]
    · simp [coordinate_basis,h,faceCoeff]
  · simp

theorem faceCoeff_coordinate_of_mem (x : V) (u : E L V) {t : Finset V} (ht : x ∈ t) :
    faceCoeff (coordinate L x u) t = 0 := by
  classical
  have H := congrArg ((faceCoeffMap t).comp (coordinate L x))
    ((faceBasis (K := L)).sum_repr u)
  have he : (∑ s : Finset V, faceCoeff u s * faceCoeff (coordinate L x (faceBasis s)) t) =
      faceCoeff (coordinate L x u) t := by
    simpa only [map_sum,map_smul,LinearMap.comp_apply,faceCoeffMap_apply,smul_eq_mul,faceCoeff] using H
  rw [← he]
  apply Finset.sum_eq_zero
  intro s _
  have hn : t ≠ s.erase x := fun e => (Finset.notMem_erase x s) (e ▸ ht)
  by_cases h : x ∈ s <;> simp [coordinate_basis,h,faceCoeff,hn]

theorem strictLead_coordinate (w : V → ℕ) {u : E L V} {s : Finset V}
    (hu : StrictLead w u s) {x : V} (hx : x ∈ s) :
    StrictLead w (coordinate L x u) (s.erase x) := by
  have hnot := Finset.notMem_erase x s
  refine ⟨?_,fun t hne hnz => ?_⟩
  · rw [faceCoeff_coordinate_of_notMem x u hnot, Finset.insert_erase hx]
    exact mul_ne_zero hu.1 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · have hxt : x ∉ t := fun ht => hnz (faceCoeff_coordinate_of_mem x u ht)
    rw [faceCoeff_coordinate_of_notMem x u hxt] at hnz
    have hu' : faceCoeff u (insert x t) ≠ 0 := fun h => hnz (by simp [h])
    have hs' : insert x t ≠ s := fun e =>
      hne (by simpa only [Finset.erase_insert hxt] using congrArg (fun z : Finset V => z.erase x) e)
    have h := hu.2 _ hs' hu'
    have hst : weight w s = w x + weight w (s.erase x) := by
      conv_lhs => rw [← Finset.insert_erase hx]
      unfold weight
      rw [Finset.sum_insert hnot]
    have hst' : weight w (insert x t) = w x + weight w t := by
      unfold weight
      rw [Finset.sum_insert hxt]
    omega

/-- Stability under contractions makes the simultaneous leading family a
simplicial complex. No genericity assumption is needed for this part. -/
theorem pivots_erase_closed (w : V → ℕ) (U : Submodule L (E L V))
    (hU : ∀ x u, u ∈ U → coordinate L x u ∈ U) {s : Finset V} (hs : s ∈ pivots w U)
    (x : V) : s.erase x ∈ pivots w U := by
  by_cases hx : x ∈ s
  · obtain ⟨u,hu,hu'⟩ := mem_pivots.mp hs
    exact mem_pivots.mpr ⟨coordinate L x u,hU x u hu,strictLead_coordinate w hu' hx⟩
  · simpa [Finset.erase_eq_of_notMem hx] using hs

#print axioms pivots_erase_closed

end HTTrees.Exterior
