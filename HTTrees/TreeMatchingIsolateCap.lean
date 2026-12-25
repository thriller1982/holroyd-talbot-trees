module

public import HTTrees.TreeTerminalWeight

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem matching_low_isolates_on_support_or_leaf {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 3≤Fintype.card V)
    (hTwo : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card≤2)
    (hNo : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0)
    {b : ℕ} (hb : 2≤b)
    (hOne : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=1 → (c1SupportNeighbors G v).card≤b)
    (v : V) (hv : v∈supportVertices G ∨ ∃ u,LeafAt G v u) :
    (isolatedOn G (outsideClosed G Finset.univ v)).card≤b := by
  rcases hv with hSupp | ⟨u,hLeaf⟩
  · have Hpos := c1_mem_support_iff_card_pos.mp hSupp
    have H := hTwo v hSupp
    by_cases h : (leavesAt G Finset.univ v).card=2
    · have R := c1_isolated_link_le_support_neighbors hG (by omega) v (b:=2) (fun w hw => by
        by_cases hS : w∈supportVertices G
        · exact hTwo w hS
        · by_contra! L
          exact hS (c1_mem_support_iff_card_pos.mpr (by omega)))
      change _≤2*(c1SupportNeighbors G v).card at R
      rw [hNo v hSupp h,mul_zero] at R
      omega
    · have hcap : (c1SupportNeighbors G v).card≤b := hOne v hSupp (by omega)
      have R := c1_isolated_link_le_support_neighbors hG (by omega) v (b:=1) (fun w hw => by
        by_cases hS : w∈supportVertices G
        · by_contra! L
          have D : (leavesAt G Finset.univ w).card=2 := by have := hTwo w hS; omega
          have E : v∈c1SupportNeighbors G w := Finset.mem_inter.mpr
            ⟨mem_fractionalNeighbors.mpr (mem_fractionalNeighbors.mp hw).symm,hSupp⟩
          rw [Finset.card_eq_zero.mp (hNo w hS D)] at E
          exact Finset.notMem_empty v E
        · by_contra! L
          exact hS (c1_mem_support_iff_card_pos.mpr (by omega)))
      rw [one_mul] at R
      exact R.trans hcap
  · have E : fractionalNeighbors G v={u} := by
      ext w
      exact ⟨fun h => Finset.mem_singleton.mpr (hLeaf.2 w (mem_fractionalNeighbors.mp h)),
        fun h => mem_fractionalNeighbors.mpr ((Finset.mem_singleton.mp h).symm ▸ hLeaf.1)⟩
    have K := c1_isolated_link_card_bound hG (by omega) v
    rw [E,Finset.sum_singleton] at K
    exact K.trans ((hTwo u (mem_supportVertices.mpr ⟨v,hLeaf⟩)).trans hb)

#print axioms matching_low_isolates_on_support_or_leaf

end HTTrees.Exterior
