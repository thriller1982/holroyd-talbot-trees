module

public import HTTrees.C1IsolateCounts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

noncomputable def c1TreeLeaves (G : SimpleGraph V) : Finset V :=
  Finset.univ.biUnion (leavesAt G Finset.univ)

noncomputable def c1DoubleSupports (G : SimpleGraph V) : Finset V :=
  (supportVertices G).filter (fun w => (leavesAt G Finset.univ w).card=2)

theorem c1_mem_support_iff_card_pos {G : SimpleGraph V} {v : V} :
    v∈supportVertices G ↔ 0<(leavesAt G Finset.univ v).card := by
  rw [mem_supportVertices,Finset.card_pos]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun z _ => hy.2 z⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨_,ha,hu⟩ := mem_leavesAt.mp hy
    exact ⟨y,ha,fun z h => hu z (Finset.mem_univ _) h⟩

private theorem c1_leaf_count_as_indicators {G : SimpleGraph V} {v : V}
    (hB : (leavesAt G Finset.univ v).card≤2) :
    (leavesAt G Finset.univ v).card =
      (if v∈supportVertices G then 1 else 0)+(if v∈c1DoubleSupports G then 1 else 0) := by
  classical
  have E := c1_mem_support_iff_card_pos (G:=G) (v:=v)
  simp only [c1DoubleSupports,Finset.mem_filter,E]
  let n := (leavesAt G Finset.univ v).card
  change n=(if 0<n then 1 else 0)+(if 0<n ∧ n=2 then 1 else 0)
  change n≤2 at hB
  interval_cases n <;> decide

private theorem c1_leaf_count_sum_as_incidence (G : SimpleGraph V) (D : Finset V)
    (hB : ∀ v∈D,(leavesAt G Finset.univ v).card≤2) :
    ∑ v∈D,(leavesAt G Finset.univ v).card =
      (D∩supportVertices G).card+(D∩c1DoubleSupports G).card := by
  classical
  rw [show (∑ v∈D,(leavesAt G Finset.univ v).card) =
      ∑ v∈D,((if v∈supportVertices G then 1 else 0)+(if v∈c1DoubleSupports G then 1 else 0)) from
    Finset.sum_congr rfl fun v hv => c1_leaf_count_as_indicators (hB v hv)]
  rw [Finset.sum_add_distrib,← Finset.card_filter,← Finset.card_filter,Finset.filter_mem_eq_inter,
    Finset.filter_mem_eq_inter]

theorem c1_core_isolate_excess_leaves {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤Fintype.card V) (root : V) (C : Finset V)
    (hC : ∀ v∈C,∀ w, ¬ LeafAt G v w)
    (hB : ∀ w,(leavesAt G Finset.univ w).card≤2) :
    ∑ v∈C,((isolatedOn G (outsideClosed G Finset.univ v)).card-2)≤(c1TreeLeaves G).card := by
  have E (v : V) (hv : v∈C) :
      (isolatedOn G (outsideClosed G Finset.univ v)).card =
        (fractionalNeighbors G v∩supportVertices G).card+
        (fractionalNeighbors G v∩c1DoubleSupports G).card := by
    rw [c1_isolated_link_card_eq hG hn (hC v hv)]
    exact c1_leaf_count_sum_as_incidence G _ (fun z _ => hB z)
  have L := tree_neighbor_incidence_excess hG root C (supportVertices G)
  have R := tree_neighbor_incidence_excess hG root C (c1DoubleSupports G)
  calc
    _ ≤∑ v∈C,(((fractionalNeighbors G v∩supportVertices G).card-1)+
             ((fractionalNeighbors G v∩c1DoubleSupports G).card-1)) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [E v hv]
      omega
    _ ≤_ := by
      rw [Finset.sum_add_distrib,c1TreeLeaves,Finset.card_biUnion (leavesAt_pairwise_disjoint G Finset.univ),
        c1_leaf_count_sum_as_incidence G _ (fun w _=>hB w),Finset.univ_inter,Finset.univ_inter]
      exact add_le_add L R

#print axioms c1_core_isolate_excess_leaves

end HTTrees.Exterior
