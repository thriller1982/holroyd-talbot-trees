module

public import HTTrees.TreeMatchingGraphSurvival
public import HTTrees.C1SupportHitBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem matching_neighbor_support_hit_lower {G : SimpleGraph V} (hG : G.IsTree)
    [Nontrivial V] {v : V} {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (S : Finset V) (hCard : S.card≤10) (Δ : ℚ)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    (hS : ∀ w∈S, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y ≠ v) ∧
      Δ≤vertexMomentL G Finset.univ w r X) :
    (1401/401)*(1-(1000/1401 : ℚ)^S.card)*Δ≤neighborHitValue G v r S := by
  induction S using Finset.induction_on with
  | empty => simp [neighborHitValue,Finset.sdiff_empty]
  | @insert w S hw ih =>
    obtain ⟨hvw,hP,hDw⟩ := hS w (Finset.mem_insert_self _ _)
    have hS' (z : V) (hz : z∈S) := hS z (Finset.mem_insert_of_mem hz)
    obtain ⟨y,hy,_⟩ := hP
    have ws : w∈supportVertices G := mem_supportVertices.mpr ⟨y,hy⟩
    have s9 : S.card≤9 := by rw [Finset.card_insert_of_notMem hw] at hCard; omega
    have L := (matching_support_prefix_survival hG hvw ws hr hm S s9 hTwo hNo hDeg (fun z hz =>
      ⟨(hS' z hz).1,fun e => hw (e ▸ hz),(hS' z hz).2.1⟩)).2
    rw [← vertexMomentL_eq_domainMoment G Finset.univ w (by omega) X] at L
    have H := mul_le_mul_of_nonneg_left hDw (show (0:ℚ)≤(1000/1401)^S.card by positivity)
    have I := ih (by omega) hS'
    rw [neighbor_hit_increment (by omega) hvw hw,Finset.card_insert_of_notMem hw,pow_succ]
    linarith only [L,H,I]

theorem matching_neighbor_support_moment_lower {G : SimpleGraph V} (hG : G.IsTree)
    [Nontrivial V] {v : V} {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (S : Finset V) (hCard : S.card≤10) (Δ : ℚ)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    (hS : ∀ w∈S, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y ≠ v) ∧
      Δ≤vertexMomentL G Finset.univ w r X) :
    (1401/401)*(1-(1000/1401 : ℚ)^S.card)*Δ≤momentL G Finset.univ r X-vertexMomentL G Finset.univ v r 1 := by
  refine (matching_neighbor_support_hit_lower hG hr hm S hCard Δ hTwo hNo hDeg hS).trans
    (neighbor_partial_hit_le hG.isAcyclic (by omega) hm (fun w hw => (hS w hw).1) ?_)
  have K := tree_neighbor_support_domain_admissible hm (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1⟩)
  rw [show ((2*r-2 : ℕ) : ℤ)=2*(r : ℤ)-1-1 by omega]
  exact K.lower

#print axioms matching_neighbor_support_moment_lower

end HTTrees.Exterior
