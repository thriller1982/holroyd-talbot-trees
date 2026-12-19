module

public import HTTrees.ForestIsolatedRank
public import HTTrees.ForestVertexMoments

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem forest_unique_common_neighbor (hG : G.IsAcyclic) {u v x y : V} (huv : u≠v)
    (hu : G.Adj u x) (hv : G.Adj x v) (hu' : G.Adj u y) (hv' : G.Adj y v) : x=y := by
  let p := SimpleGraph.Walk.cons hu hv.toWalk
  let q := SimpleGraph.Walk.cons hu' hv'.toWalk
  have hp : p.IsPath := hv.isPath_toWalk.cons (by simp [SimpleGraph.Adj.toWalk,hu.ne,huv])
  have hq : q.IsPath := hv'.isPath_toWalk.cons (by simp [SimpleGraph.Adj.toWalk,hu'.ne,huv])
  have H := (hG.subsingleton_path u v).elim (⟨p,hp⟩ : G.Path u v) ⟨q,hq⟩
  exact congrArg (fun w : G.Path u v => w.val.snd) H

/-- An isolated vertex outside the closed neighborhood of v has at
most one original neighbor in the induced domain. -/
theorem forest_link_isolated_neighbor_unique (hG : G.IsAcyclic) {D : Finset V} {v u : V}
    (hi : u∈isolatedOn G (outsideClosed G D v)) {x y : V}
    (hx : x∈D) (hy : y∈D) (hux : G.Adj u x) (huy : G.Adj u y) : x=y := by
  have H := mem_isolatedOn.mp hi
  obtain ⟨_,hne,hna⟩ := mem_outsideClosed.mp H.1
  have Hn (z : V) (hz : z∈D) (huz : G.Adj u z) : G.Adj z v := by
    by_contra hn
    have Hne : z≠v := fun h => hna (by subst z; exact huz.symm)
    have hc : z∈outsideClosed G D v := mem_outsideClosed.mpr ⟨hz,Hne,fun h => hn h.symm⟩
    exact H.2 z hc huz
  exact forest_unique_common_neighbor hG hne hux (Hn x hx hux) huy (Hn y hy huy)

#print axioms forest_link_isolated_neighbor_unique

end HTTrees
