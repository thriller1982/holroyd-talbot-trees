module

public import HTTrees.RelativeExact
public import HTTrees.ExteriorTrdeg
public import HTTrees.ExteriorRank

@[expose] public section

namespace HTTrees.Exterior

open Cardinal ExactCover

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L]
  [LinearOrder V] [CharZero L]

/-- Initial exactness of an induced-forest quotient in positive degree.
The small forest needs exactness one degree below the large forest. -/
theorem forest_relative_exact_at_succ {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) {J D : Finset V} (hJD : J ⊆ D) {m j : ℕ}
    (hJ : MinRankOn G J m) (hD : MinRankOn G D m)
    (htrJ : ((J.card-m+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (a '' (J : Set V))))
    (htrD : ((D.card-m+(j+1) : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (a '' (D : Set V))))
    {w : E L V} (hw : w ∈ degreeSpace G D (j+1)) (hwb : contraction a w ∈ degreeSpace G J j) :
    ∃ z ∈ degreeSpace G D (j+2), w - contraction a z ∈ degreeSpace G J (j+1) := by
  apply relative_exact_lift (contraction_sq_eq_zero a) _ _ _ hw hwb
  · apply Submodule.span_mono
    rintro u ⟨s,hs,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := mem_degreeFaces.mp hs
    exact ⟨s,mem_degreeFaces.mpr ⟨h₁.trans hJD,h₂,h₃⟩,rfl⟩
  · intro y hy
    obtain ⟨hm,hz⟩ := mem_cycleSpace.mp hy
    exact forest_exact_of_trdeg hG a J hJ htrJ hm hz
  · intro y hy
    obtain ⟨hm,hz⟩ := mem_cycleSpace.mp hy
    exact forest_exact_of_trdeg hG a D hD htrD hm hz

theorem forest_relative_exact_at_zero {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) (J D : Finset V) {m : ℕ} (hD : MinRankOn G D m)
    (htrD : ((D.card-m : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (a '' (D : Set V))))
    {w : E L V} (hw : w ∈ degreeSpace G D 0) :
    ∃ z ∈ degreeSpace G D 1, w - contraction a z ∈ degreeSpace G J 0 := by
  obtain ⟨z,hz,hzy⟩ := forest_exact_of_trdeg hG a D hD
    (by simpa using htrD) hw (contraction_degree_zero G D a hw)
  exact ⟨z,hz,by rw [hzy,sub_self]; exact Submodule.zero_mem _⟩

#print axioms forest_relative_exact_at_zero
#print axioms forest_relative_exact_at_succ

end HTTrees.Exterior
