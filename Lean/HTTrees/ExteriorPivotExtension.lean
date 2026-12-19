module

public import HTTrees.ExteriorPivotLink
public import HTTrees.ExteriorGradeProjection

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [LinearOrder V] [Fintype V]

@[simp] theorem faceCoeff_projectDegree (k : ℕ) (u : E L V) (s : Finset V) :
    faceCoeff (projectDegree L k u) s = if s.card=k then faceCoeff u s else 0 := by
  by_cases hs : s.card=k
  · have H : (faceCoeffMap s).comp (projectDegree L k) = (faceCoeffMap (L:=L) s) := by
      apply (faceBasis (K:=L) (V:=V)).ext
      intro t
      change faceCoeff (projectDegree L k (faceBasis t)) s=faceCoeff (faceBasis t) s
      rw [projectDegree_basis]
      by_cases ht : t.card=k
      · rw [if_pos ht]
      · have ht' : t≠s := fun h => ht (h.symm ▸ hs)
        simp [ht,ht',faceCoeff,Module.Basis.repr_self]
    rw [if_pos hs]
    exact DFunLike.congr_fun H u
  · have H : (faceCoeffMap s).comp (projectDegree L k) = 0 := by
      apply (faceBasis (K:=L) (V:=V)).ext
      intro t
      change faceCoeff (projectDegree L k (faceBasis t)) s=0
      rw [projectDegree_basis]
      by_cases ht : t.card=k
      · have ht' : t≠s := fun h => hs (h ▸ ht)
        simp [ht,ht',faceCoeff,Module.Basis.repr_self]
      · simp [ht,faceCoeff]
    rw [if_neg hs]
    exact DFunLike.congr_fun H u

theorem strictLead_projectDegree {a : V → ℕ} {u : E L V} {s : Finset V}
    (hu : StrictLead a u s) : StrictLead a (projectDegree L s.card u) s := by
  refine ⟨by simpa using hu.1,?_⟩
  intro t ht h0
  rw [faceCoeff_projectDegree] at h0
  by_cases H : t.card=s.card
  · exact hu.2 t ht (by simpa [H] using h0)
  · simp [H] at h0

theorem projectDegree_projection (k : ℕ) (u : E L V) :
    projectDegree L k (projectDegree L k u)=projectDegree L k u := by
  apply (faceBasis (K:=L) (V:=V)).repr.injective
  ext s
  change faceCoeff (projectDegree L k (projectDegree L k u)) s=faceCoeff (projectDegree L k u) s
  simp only [faceCoeff_projectDegree]
  split <;> simp_all

/-- At the least active vertex, grade-exactness gives extension of every
initial face of the matching grade which omits that vertex. -/
theorem lex_pivot_extend_of_exact_grade {D : Finset V} {U : Submodule L (E L V)} {x : V}
    (hU : MonomialSupportOn D U) (hmin : ∀ v∈D, x≤v)
    (hproj : ∀ k w, w∈U → projectDegree L k w∈U)
    {s : Finset V} (hs : s∈pivots (lexWeight V) U) (hx : x∉s)
    (hExact : ∀ w∈U, projectDegree L s.card w=w → coordinate L x w=0 →
      w∈U.map (coordinate L x)) :
    insert x s∈pivots (lexWeight V) U := by
  obtain ⟨u,hu,hl⟩ := mem_pivots.mp hs
  let z := projectDegree L s.card u
  have hz : z∈U := hproj _ _ hu
  have H := strictLead_projectDegree hl
  have hz0 : coordinate L x z=0 := by
    -- Directly use the leading coefficient characterization on this representative.
    apply (faceBasis (K:=L) (V:=V)).repr.injective
    ext t
    change faceCoeff (coordinate L x z) t=faceCoeff (0 : E L V) t
    rw [show faceCoeff (0 : E L V) t=0 by simp [faceCoeff]]
    by_cases ht : x∈t
    · exact faceCoeff_coordinate_of_mem x z ht
    · rw [faceCoeff_coordinate_of_notMem x z ht]
      have En : faceCoeff z (insert x t)=0 := by
        by_contra hn
        have hpriority : weight (lexWeight V) s<weight (lexWeight V) (insert x t) := by
          apply (weight_lex_compare (insert x t) s).mpr
          exact ⟨x,Finset.mem_insert_self _ _,hx,fun y hy _ =>
            lt_of_le_of_ne (hmin y (hU z hz s H.1 hy)) (fun e => hx (e.symm ▸ hy))⟩
        exact (not_lt_of_ge hpriority.le) (H.2 _ (fun e => hx (e ▸ Finset.mem_insert_self _ _)) hn)
      rw [En,zero_mul]
  have HM := hExact z hz (projectDegree_projection _ _) hz0
  exact ((lex_pivot_link_iff hU hmin).mp (mem_pivots.mpr ⟨z,HM,H⟩)).2

#print axioms lex_pivot_extend_of_exact_grade

end HTTrees.Exterior
