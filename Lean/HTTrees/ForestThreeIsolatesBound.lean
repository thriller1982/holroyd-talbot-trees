module

public import HTTrees.ForestLeafMultiplicity
public import HTTrees.ForestDoubleSupport

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem forest_distinct_neighbors_not_adj (hG : G.IsAcyclic) {v u w : V}
    (huv : G.Adj v u) (hwv : G.Adj v w) (huw : u≠w) : ¬ G.Adj u w := by
  intro hadj
  let p := SimpleGraph.Walk.cons huv.symm hwv.toWalk
  have hp : p.IsPath := hwv.isPath_toWalk.cons (by simp [SimpleGraph.Adj.toWalk,huv.ne.symm,huw])
  have he := hG.eq_snd_of_adj_start hp hadj (by simp [p,SimpleGraph.Adj.toWalk])
  exact hwv.ne (by simpa [p] using he.symm)

theorem leavesAt_card_le_three {D : Finset V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 2≤r) (hm : IsAdmissible G D (2*r))
    (hP : 0<momentL G D r X)
    (hstar : ∀ w∈D, vertexMomentL G D w r 1<(823/1000)*momentL G D r X)
    {u : V} (hu : u∈D) : (leavesAt G D u).card≤3 := by
  by_contra! h
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0<(leavesAt G D u).card)
  have Hw := hstar w (mem_leavesAt.mp hw).1
  have Hd := forest_leaf_star_eq hw hu r
  have Hhalf := forest_link_first_moment_le_half hG hu (by omega) hm
  have Hmult := leaf_star_at_least_link_total_add_multiplicity hG hu hw hr hm
  have Hpos : 0<vertexMomentL G D u r X := by linarith only [Hw,Hd,hP]
  have H3 : (3:ℚ)≤(((leavesAt G D u).card-1 : ℕ) : ℚ) := by
    exact_mod_cast (show 3≤(leavesAt G D u).card-1 by omega)
  have H := mul_le_mul_of_nonneg_right H3 Hpos.le
  linarith only [H,Hw,Hd,Hhalf,Hmult,hP]

/-- The deletion link of a large vertex star has at most three isolated
vertices once every leaf star obeys the first-row cap. -/
theorem forest_link_isolated_card_le_three {D : Finset V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G D (2*r)) {v : V} (hv : v∈D)
    (hne : ∀ w∈D, ∃ u∈D, G.Adj w u)
    (hP : 0<momentL G D r X)
    (hstar : ∀ w∈D, vertexMomentL G D w r 1<(823/1000)*momentL G D r X)
    (hY : (774/1000)*momentL G D r X<vertexMomentL G D v r 1) :
    (isolatedOn G (outsideClosed G D v)).card≤3 := by
  apply isolated_link_card_le_of_unique_support hG hne _ (fun u hu => leavesAt_card_le_three hG (by omega) hm hP hstar hu)
  intro u hu w hw huv hwv hLu hLw
  by_contra hne'
  obtain ⟨x,hx⟩ := hLu
  obtain ⟨y,hy⟩ := hLw
  have Hx := forest_leaf_star_eq hx hu r
  have Hy := forest_leaf_star_eq hy hw r
  have HSx := hstar x (mem_leavesAt.mp hx).1
  have HSy := hstar y (mem_leavesAt.mp hy).1
  have hno := forest_distinct_neighbors_not_adj hG huv hwv hne'
  have Hpair := double_support_loss_le hG hv hu hw huv hwv hne' hno hr hm
  have Hhalf := double_link_moment_le_half hG hu hw (fun h => hne' h.symm) hno hr hm
  linarith only [Hx,Hy,HSx,HSy,Hpair,Hhalf,hY,hP]

#print axioms forest_link_isolated_card_le_three

end HTTrees.ForestAnalytic
