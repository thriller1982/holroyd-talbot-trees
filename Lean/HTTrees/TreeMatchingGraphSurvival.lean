module

public import HTTrees.TreeConnectedDeletionLeaves
public import HTTrees.TreeMatchingImprovedSurvival

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

private theorem neighbor_nonadj {G : SimpleGraph V} (hG : G.IsTree)
    {v x w : V} (hx : G.Adj v x) (hw : G.Adj v w) : ¬ G.Adj x w := by
  intro h
  rcases hG.dist_eq_dist_add_one_of_adj v h with E|E <;>
    simp [SimpleGraph.dist_eq_one_iff_adj.mpr hx,SimpleGraph.dist_eq_one_iff_adj.mpr hw] at E

/-- Removing an arbitrary list of other support neighbours preserves
minimum rank and gives the exact multiplicative survival bound. -/
theorem matching_support_prefix_survival {G : SimpleGraph V} (hG : G.IsTree)
    [Nontrivial V] {v x : V} (hx : G.Adj v x) (xs : x∈supportVertices G) {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (S : Finset V) (hCard : S.card≤9)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    (hS : ∀ w∈S, G.Adj v w ∧ w ≠ x ∧ ∃ y : V, LeafAt G y w ∧ y ≠ v) :
    let D := outsideClosed G Finset.univ x
    IsAdmissible G (D \ S) (2*(r : ℤ)-1) ∧
    (1000/1401 : ℚ)^S.card*domainMoment G D (r-1) X≤domainMoment G (D \ S) (r-1) X := by
  classical
  let D := outsideClosed G Finset.univ x
  change IsAdmissible G (D \ S) (2*(r : ℤ)-1) ∧ _
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sdiff_empty,Finset.card_empty,pow_zero,one_mul,le_refl,and_true]
    exact hm.outsideClosed (Finset.mem_univ x)
  | @insert w S hw ih =>
    obtain ⟨hwv,hwx,y,hy,hyv⟩ := hS w (Finset.mem_insert_self _ _)
    have hS8 : S.card≤8 := by rw [Finset.card_insert_of_notMem hw] at hCard; omega
    obtain ⟨hAd,hLe⟩ := ih (by omega) (fun z hz => hS z (Finset.mem_insert_of_mem hz))
    have hwD : w∈D \ S := Finset.mem_sdiff.mpr
      ⟨mem_outsideClosed.mpr ⟨Finset.mem_univ _,hwx,neighbor_nonadj hG hx hwv⟩,hw⟩
    have hyD : y∈D \ S := by
      refine Finset.mem_sdiff.mpr ⟨mem_outsideClosed.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
      · intro h
        have E : G.Adj x w := by simpa [h] using hy.1
        exact neighbor_nonadj hG hx hwv E
      · intro h
        exact hwx (hy.2 x h.symm).symm
      · intro h
        exact hwv.ne (hy.2 v (hS y (Finset.mem_insert_of_mem h)).1.symm)
    have hY : y∈leavesAt G (D \ S) w := mem_leavesAt.mpr ⟨hyD,hy.1,fun z _ => hy.2 z⟩
    have DE : D \ insert w S=(D \ S).erase w := by ext z; simp [and_assoc,and_left_comm]
    have hR : IsAdmissible G ((D \ S).erase w) (2*(r : ℤ)-1) := by
      exact hAd.erase_support hyD hy.1 (fun z _ hz => hy.2 z hz)
    have ws : w∈supportVertices G := mem_supportVertices.mpr ⟨y,hy⟩
    have I := matching_survival_delete_isolates hG hx hwv xs ws S
      (fun z hz => (hS z (Finset.mem_insert_of_mem hz)).1) hS8 hTwo hNo hDeg
    have Eq : outsideClosed G (D \ S) w=Finset.univ \ (clipClosed G x∪clipClosed G w∪S) := by
      ext z
      simp only [D,mem_outsideClosed,Finset.mem_sdiff,Finset.mem_univ,true_and,
        Finset.mem_union,mem_clipClosed]
      tauto
    have H := matching_forest_support_survival hG.isAcyclic hwD hY hr hAd (by rw [Eq]; exact I)
    rw [DE,Finset.card_insert_of_notMem hw,pow_succ]
    refine ⟨hR,?_⟩
    have L := mul_le_mul_of_nonneg_right hLe (show (0:ℚ)≤1000/1401 by norm_num)
    linarith only [H,L]

#print axioms matching_support_prefix_survival

end HTTrees.Exterior
