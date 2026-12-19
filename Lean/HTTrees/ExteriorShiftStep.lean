module

public import HTTrees.ExteriorPivotClosure
public import HTTrees.ExteriorHomotopy

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {L V : Type*} [Field L] [LinearOrder V] [Fintype V]

theorem faceCoeff_insertOperator_of_mem (x : V) (u : E L V) {t : Finset V} (ht : x ∈ t) :
    faceCoeff (insertOperator L x u) t =
      faceCoeff u (t.erase x) * (-1) ^ position (t.erase x) x := by
  classical
  have H := congrArg ((faceCoeffMap t).comp (insertOperator L x))
    ((faceBasis (K := L)).sum_repr u)
  have he : (∑ s : Finset V, faceCoeff u s * faceCoeff (insertOperator L x (faceBasis s)) t) =
      faceCoeff (insertOperator L x u) t := by
    simpa only [map_sum,map_smul,LinearMap.comp_apply,faceCoeffMap_apply,smul_eq_mul,faceCoeff] using H
  rw [← he, Finset.sum_eq_single (t.erase x)]
  · simp [insertOperator_basis,Finset.insert_erase ht,faceCoeff]
  · intro s _ hns
    by_cases h : x ∈ s
    · simp [insertOperator_basis,h,faceCoeff]
    · have hne : t ≠ insert x s := by
        intro e
        have he := congrArg (fun z : Finset V => z.erase x) e.symm
        exact hns (by simpa only [Finset.erase_insert h] using he)
      simp [insertOperator_basis,h,faceCoeff,hne]
  · simp

theorem faceCoeff_insertOperator_of_notMem (x : V) (u : E L V) {t : Finset V} (ht : x ∉ t) :
    faceCoeff (insertOperator L x u) t = 0 := by
  classical
  have H := congrArg ((faceCoeffMap t).comp (insertOperator L x))
    ((faceBasis (K := L)).sum_repr u)
  have he : (∑ s : Finset V, faceCoeff u s * faceCoeff (insertOperator L x (faceBasis s)) t) =
      faceCoeff (insertOperator L x u) t := by
    simpa only [map_sum,map_smul,LinearMap.comp_apply,faceCoeffMap_apply,smul_eq_mul,faceCoeff] using H
  rw [← he]
  apply Finset.sum_eq_zero
  intro s _
  have hn : t ≠ insert x s := fun e => ht (e.symm ▸ Finset.mem_insert_self _ _)
  by_cases h : x ∈ s <;> simp [insertOperator_basis,h,faceCoeff,hn]

theorem strictLead_insertOperator (w : V → ℕ) {u : E L V} {s : Finset V}
    (hu : StrictLead w u s) {x : V} (hx : x ∉ s) :
    StrictLead w (insertOperator L x u) (insert x s) := by
  refine ⟨?_,fun t hne hnz => ?_⟩
  · rw [faceCoeff_insertOperator_of_mem x u (Finset.mem_insert_self _ _),Finset.erase_insert hx]
    exact mul_ne_zero hu.1 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · have hxt : x ∈ t := by
      by_contra ht
      exact hnz (faceCoeff_insertOperator_of_notMem x u ht)
    rw [faceCoeff_insertOperator_of_mem x u hxt] at hnz
    have hu' : faceCoeff u (t.erase x) ≠ 0 := fun h => hnz (by simp [h])
    have hs' : t.erase x ≠ s := fun e => hne
      ((Finset.insert_erase hxt).symm.trans (congrArg (insert x) e))
    have h := hu.2 _ hs' hu'
    have hst : weight w t = w x + weight w (t.erase x) := by
      conv_lhs => rw [← Finset.insert_erase hxt]
      unfold weight
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
    have hst' : weight w (insert x s) = w x + weight w s := by
      unfold weight
      rw [Finset.sum_insert hx]
    omega

noncomputable def shearExterior (c : L) (lo hi : V) : E L V →ₗ[L] E L V :=
  LinearMap.id + c • (insertOperator L lo).comp (coordinate L hi)

omit [Fintype V] in
theorem strictLead_add_smul_higher (w : V → ℕ) {u v : E L V} {s t : Finset V}
    (hu : StrictLead w u s) (hv : StrictLead w v t) (hst : weight w s < weight w t)
    {c : L} (hc : c ≠ 0) : StrictLead w (u + c • v) t := by
  have hvanish (q : Finset V) (hq : weight w s < weight w q) : faceCoeff u q = 0 := by
    by_contra hn
    have hne : q ≠ s := fun e => (ne_of_lt hq) (congrArg (weight w) e.symm)
    exact (not_lt_of_ge hq.le) (hu.2 q hne hn)
  have fac (q : Finset V) : faceCoeff (u + c • v) q = faceCoeff u q + c * faceCoeff v q := by
    simp [faceCoeff]
  refine ⟨?_,fun q hne hq => ?_⟩
  · rw [fac,hvanish t hst,zero_add]
    exact mul_ne_zero hc hv.1
  · by_contra hn
    have he : faceCoeff v q = 0 := by
      by_contra hq'
      exact hn (hv.2 q hne hq')
    rw [fac,hvanish q (lt_of_lt_of_le hst (le_of_not_gt hn)),he,mul_zero,add_zero] at hq
    exact hq rfl

/-- A nonzero shear forces the pivot corresponding to replacement by a
higher-weight coordinate whenever the pivot family is invariant under the
shear. No derivative of row echelon representatives is needed here. -/
theorem mem_pivots_replace_of_shear_invariant (w : V → ℕ) {U : Submodule L (E L V)}
    {s : Finset V} (hs : s ∈ pivots w U) {lo hi : V} (hhi : hi ∈ s) (hlo : lo ∉ s)
    (hweight : w hi < w lo) {c : L} (hc : c ≠ 0)
    (hinv : pivots w (U.map (shearExterior c lo hi)) = pivots w U) :
    insert lo (s.erase hi) ∈ pivots w U := by
  obtain ⟨u,hu,hlead⟩ := mem_pivots.mp hs
  have hlo' : lo ∉ s.erase hi := fun h => hlo (Finset.mem_of_mem_erase h)
  have hsecond := strictLead_insertOperator w (strictLead_coordinate w hlead hhi) hlo'
  have hlt : weight w s < weight w (insert lo (s.erase hi)) := by
    have hst : weight w s = w hi + weight w (s.erase hi) := by
      conv_lhs => rw [← Finset.insert_erase hhi]
      unfold weight
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
    have hst' : weight w (insert lo (s.erase hi)) = w lo + weight w (s.erase hi) := by
      unfold weight
      rw [Finset.sum_insert hlo']
    omega
  rw [← hinv]
  exact mem_pivots.mpr ⟨shearExterior c lo hi u, Submodule.mem_map.mpr ⟨u,hu,rfl⟩,
    strictLead_add_smul_higher w hlead hsecond hlt hc⟩

#print axioms mem_pivots_replace_of_shear_invariant

end HTTrees.Exterior
