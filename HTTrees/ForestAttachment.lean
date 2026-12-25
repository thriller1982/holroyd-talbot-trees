module

public import HTTrees.ForestComponentRanks
public import HTTrees.ForestNormalizedDeletion
public import HTTrees.ForestArmAssembly

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- At a parent attachment the two deletion branches use the same
normalization on the arm side. No structural induction is assumed. -/
theorem forest_attachment_series (G : SimpleGraph V) (D A B J : Finset V)
    {x z : V} (hx : x ∈ D)
    (hErase : D.erase x = A∪J) (hClosed : outsideClosed G D x = B∪(J.erase z))
    (hBA : B ⊆ A) (hAJ : Disjoint A J)
    (hAdj : ∀ a ∈ A, ∀ b ∈ J, ¬ G.Adj a b) (n m : ℤ) :
    forestH G D (n+m) =
      forestH G A n*forestH G J m + X*forestH G B n*forestH G (J.erase z) (m-1) := by
  have hd : Disjoint B (J.erase z) := hAJ.mono hBA (Finset.erase_subset _ _)
  have he : ∀ a ∈ B, ∀ b ∈ J.erase z, ¬ G.Adj a b :=
    fun a ha b hb => hAdj a (hBA ha) b (Finset.mem_of_mem_erase hb)
  rw [forestH_delete G D hx,hErase,hClosed,
    show n+m-1=n+(m-1) by omega,forestH_disjoint_union G hAJ hAdj,
    forestH_disjoint_union G hd he,mul_assoc]

/-- The deletion identity and induced-subforest comparison give the
parent-side three terms used in both remaining arm estimates. -/
theorem parent_forest_terms {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hc : ForestCoefficientComparison G) {J : Finset V} {z : V} (hz : z ∈ J)
    {m : ℤ} (hm : IsAdmissible G J m) :
    let P := forestH G J m
    let Q := forestH G (J.erase z) (m-1)
    let R := forestH G (outsideClosed G J z) (m-1)
    P = (1-X)*Q+X*R ∧ CoeffNN (Q-R) ∧ CoeffNN (Q-P) ∧ SmoothNN (P-C (1-rho)*Q) := by
  dsimp only
  have H : forestH G (J.erase z) m = (1-X)*forestH G (J.erase z) (m-1) := by
    simp only [forestH,scaleAt_sub_one]
    rw [show (1-X : ℚ⟦X⟧)*(scaleAt m*geom 1*independenceSeries G (J.erase z) ratio) =
      ((1-X)*geom 1)*scaleAt m*independenceSeries G (J.erase z) ratio by ac_rfl,
      q_mul_geom,one_mul]
  have hP := forestH_delete G J hz m
  rw [H] at hP
  have he : outsideClosed G J z ⊆ J.erase z := fun a ha =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp ha).2.1,(mem_outsideClosed.mp ha).1⟩
  have hQR := hc (outsideClosed G J z) (J.erase z) (m-1) he (hm.outsideClosed hz) (hm.erase z)
  exact ⟨hP,hQR,parent_branch_comparison _ _ _ hP
    (coeffNN_forestH hG (hm.erase z)) (coeffNN_forestH hG (hm.outsideClosed hz)) hQR⟩

#print axioms forest_attachment_series
#print axioms parent_forest_terms

end HTTrees.ForestAnalytic
