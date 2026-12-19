module

public import HTTrees.ForestRelative
public import HTTrees.CovectorRestriction

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

theorem exists_maximalIn (G : SimpleGraph V) (D : Finset V) :
    ∃ s, MaximalIn G D s := by
  classical
  have hn : (independentFaces G D).Nonempty := by
    refine ⟨∅,mem_independentFaces.mpr ⟨Finset.empty_subset _,?_⟩⟩
    simp [Independent]
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image (independentFaces G D) Finset.card hn
  have H := mem_independentFaces.mp hs
  refine ⟨s,MaximalIn.of_isMaximal H.1 H.2 ?_⟩
  intro t htD htI hst
  exact (Finset.eq_of_subset_of_card_le hst (hmax t (mem_independentFaces.mpr ⟨htD,htI⟩))).ge

theorem MinRankOn.le_domain_card {G : SimpleGraph V} {D : Finset V} {m : ℕ}
    (h : MinRankOn G D m) : m ≤ D.card := by
  obtain ⟨s,hs⟩ := exists_maximalIn G D
  exact (h s hs).trans (Finset.card_le_card hs.1)

namespace Exterior

open Cardinal

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L]
  [LinearOrder V] [CharZero L]

/-- Initial exactness of an induced-forest quotient in a single ambient
coordinate field, with the original depth m and no further loss. -/
theorem forest_relative_exact_of_ambient_trdeg {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) {J D A : Finset V} (hJD : J ⊆ D) (hDA : D ⊆ A) {m j : ℕ}
    (hJ : MinRankOn G J m) (hD : MinRankOn G D m)
    (htr : ((A.card-m+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (a '' (A : Set V))))
    {w : E L V} (hw : w ∈ degreeSpace G D j)
    (hwb : contraction a w ∈ degreeSpace G J (j-1)) :
    ∃ z ∈ degreeSpace G D (j+1), w - contraction a z ∈ degreeSpace G J j := by
  have hD' := covector_trdeg_restrict_gt a hDA hD.le_domain_card htr
  cases j with
  | zero =>
    apply forest_relative_exact_at_zero (F := F) hG a J D hD _ hw
    simpa using hD'
  | succ k =>
    have H : ((A.card-m+k : ℕ) : Cardinal) ≤ ((A.card-m+(k+1) : ℕ) : Cardinal) := by
      exact_mod_cast (show A.card-m+k ≤ A.card-m+(k+1) by omega)
    have hJ' := covector_trdeg_restrict_gt a (hJD.trans hDA) hJ.le_domain_card (H.trans_lt htr)
    exact forest_relative_exact_at_succ hG a hJD hJ hD hJ' hD' hw hwb

#print axioms forest_relative_exact_of_ambient_trdeg

end Exterior
end HTTrees
