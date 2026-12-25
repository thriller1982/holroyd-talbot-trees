module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace HTTrees

variable {V : Type*} {G : SimpleGraph V}

/-- Every nonroot vertex has precisely one neighbor one level closer to the root. -/
theorem existsUnique_lowerNeighbor (hG : G.IsTree) {r v : V} (hv : v ≠ r) :
    ∃! u, G.Adj u v ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p,hp,hl⟩ := hG.connected.exists_path_of_dist r v
  have hn : ¬ p.Nil := fun hn => hv hn.eq.symm
  have he := p.adj_penultimate hn
  have hdrop := G.dist_le p.dropLast
  rw [p.length_dropLast,hl] at hdrop
  have hd : G.dist r p.penultimate + 1 = G.dist r v := by
    rcases hG.dist_eq_dist_add_one_of_adj r he with hd | hd <;> omega
  refine ⟨p.penultimate,⟨he,hd⟩,?_⟩
  intro u hu
  obtain ⟨q,hq,hlq⟩ := hG.connected.exists_path_of_dist r u
  have hL : (q.concat hu.1).length = G.dist r v := by
    rw [SimpleGraph.Walk.length_concat,hlq,hu.2]
  have hqp : (q.concat hu.1).IsPath := (q.concat hu.1).isPath_of_length_eq_dist hL
  have hh : (⟨q.concat hu.1,hqp⟩ : G.Path r v) = ⟨p,hp⟩ :=
    (hG.isAcyclic.subsingleton_path r v).elim _ _
  have H := congrArg (fun t : G.Path r v => t.val.penultimate) hh
  simpa only [SimpleGraph.Walk.penultimate_concat] using H

/-- If no level lies above a nonroot vertex, its only incident edge
is the one toward the root. -/
theorem existsUnique_neighbor_of_deepest (hG : G.IsTree) {r v : V} (hv : v ≠ r)
    (hmax : ∀ u, G.dist r u ≤ G.dist r v) : ∃! u, G.Adj u v := by
  obtain ⟨u,hu,huniq⟩ := existsUnique_lowerNeighbor hG hv
  refine ⟨u,hu.1,fun w hw => huniq w ⟨hw,?_⟩⟩
  rcases hG.dist_eq_dist_add_one_of_adj r hw with H | H
  · have := hmax w
    omega
  · exact H.symm

/-- Once an edge points away from the root, all other incident
edges at its farther endpoint point away as well. -/
theorem other_neighbor_level (hG : G.IsTree) {r u v w : V}
    (huv : G.Adj u v) (hd : G.dist r u + 1 = G.dist r v)
    (hwv : G.Adj w v) (hne : w ≠ u) : G.dist r w = G.dist r v + 1 := by
  rcases hG.dist_eq_dist_add_one_of_adj r hwv with H | H
  · exact H
  · exfalso
    have hv : v ≠ r := by
      intro he
      simp [he] at hd
    obtain ⟨p,_,hq⟩ := existsUnique_lowerNeighbor hG hv
    exact hne ((hq w ⟨hwv,H.symm⟩).trans (hq u ⟨huv,hd⟩).symm)

#print axioms existsUnique_lowerNeighbor
#print axioms existsUnique_neighbor_of_deepest
#print axioms other_neighbor_level

end HTTrees
