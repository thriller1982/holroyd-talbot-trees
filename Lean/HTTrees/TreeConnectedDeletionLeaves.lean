module

public import HTTrees.TreeTerminalSupportCounting

@[expose] public section

namespace HTTrees.Exterior

open ExactCover SimpleGraph

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

/-- Deleting a connected set from a nontrivial tree can only create
isolates that were already leaves in the original tree. -/
theorem matching_isolated_of_connected_delete_is_leaf (hG : G.IsTree)
    [Nontrivial V] {A : Finset V} (hA : (G.induce (↑A : Set V)).Preconnected)
    {v : V} (hv : v∈isolatedOn G (Finset.univ \ A)) : v∈c1TreeLeaves G := by
  classical
  let B : Set V := ↑A
  let J := G.induce B
  obtain ⟨vD,vi⟩ := mem_isolatedOn.mp hv
  have vA : v∉A := (Finset.mem_sdiff.mp vD).2
  have adjacent_in (w : V) (hw : G.Adj v w) : w∈A := by
    by_contra h
    exact vi w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩) hw
  obtain ⟨u,hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
  refine matching_leaves_mem.mpr ⟨u,hu,?_⟩
  intro w hw
  by_contra H
  let u' : B := ⟨u,adjacent_in u hu⟩
  let w' : B := ⟨w,adjacent_in w hw⟩
  obtain ⟨p⟩ := hA u' w'
  let P := p.toPath
  let f : J →g G := (SimpleGraph.Embedding.induce B).toHom
  let W := P.val.map f
  have WP : W.IsPath := P.property.map Subtype.val_injective
  have hvw : u≠w := fun e => H e.symm
  let q := SimpleGraph.Walk.cons hu.symm hw.toWalk
  have QP : q.IsPath := hw.isPath_toWalk.cons (by simp [SimpleGraph.Adj.toWalk,hu.ne.symm,hvw])
  have eq : (⟨W,WP⟩ : G.Path u w)=⟨q,QP⟩ := (hG.isAcyclic.subsingleton_path u w).elim _ _
  have memQ : v∈q.support := by simp [q,SimpleGraph.Adj.toWalk]
  have memW : v∈W.support := by rw [show W=q from congrArg Subtype.val eq]; exact memQ
  dsimp only [W] at memW
  rw [SimpleGraph.Walk.support_map] at memW
  obtain ⟨z,_,e⟩ := List.mem_map.mp memW
  exact vA (show v∈B from e ▸ z.property)

/-- The deletion neighborhoods and earlier support vertices used
in a survival step form a connected induced set. -/
theorem matching_survival_delete_preconnected {x y v : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (S : Finset V) (hS : ∀ w∈S,G.Adj v w) :
    (G.induce (↑(clipClosed G x∪clipClosed G y∪S) : Set V)).Preconnected := by
  let A := clipClosed G x∪clipClosed G y∪S
  let B : Set V := ↑A
  let J := G.induce B
  have vA : v∈A := Finset.mem_union_left _ (Finset.mem_union_left _ (mem_clipClosed.mpr (Or.inr hx.symm)))
  have xA : x∈A := Finset.mem_union_left _ (Finset.mem_union_left _ (mem_clipClosed.mpr (Or.inl rfl)))
  have yA : y∈A := Finset.mem_union_left _ (Finset.mem_union_right _ (mem_clipClosed.mpr (Or.inl rfl)))
  let v' : B := ⟨v,vA⟩
  let x' : B := ⟨x,xA⟩
  let y' : B := ⟨y,yA⟩
  have kx : J.Adj v' x' := hx
  have ky : J.Adj v' y' := hy
  have reach (w : B) : J.Reachable v' w := by
    rcases Finset.mem_union.mp w.property with hw|hw
    · rcases Finset.mem_union.mp hw with hx|hy
      · rcases mem_clipClosed.mp hx with e|e
        · have E : w=x' := Subtype.ext e
          exact E.symm ▸ kx.reachable
        · exact kx.reachable.trans (show J.Adj x' w from e).reachable
      · rcases mem_clipClosed.mp hy with e|e
        · have E : w=y' := Subtype.ext e
          exact E.symm ▸ ky.reachable
        · exact ky.reachable.trans (show J.Adj y' w from e).reachable
    · exact (show J.Adj v' w from hS w hw).reachable
  exact fun a b => (reach a).symm.trans (reach b)

/-- The deletion in the M4 survival step creates at most six
isolates from the two closed neighborhoods and two per earlier cut. -/
theorem matching_survival_delete_isolates (hG : G.IsTree) [Nontrivial V] {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y)
    (xs : x∈supportVertices G) (ys : y∈supportVertices G)
    (S : Finset V) (hS : ∀ w∈S,G.Adj v w) (hc : S.card≤8)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3) :
    (isolatedOn G (Finset.univ \ (clipClosed G x∪clipClosed G y∪S))).card≤22 := by
  classical
  let A := clipClosed G x∪clipClosed G y∪S
  let F (t : Finset V) := t.biUnion (leavesAt G Finset.univ)
  let N := c1SupportNeighbors G
  have E : isolatedOn G (Finset.univ \ A)⊆(F (N x)∪F (N y))∪F S := by
    intro w hw
    have H := matching_isolated_of_connected_delete_is_leaf hG (matching_survival_delete_preconnected hx hy S hS) hw
    obtain ⟨t,ht⟩ := matching_leaves_mem.mp H
    obtain ⟨wd,wi⟩ := mem_isolatedOn.mp hw
    have wA : w∉A := (Finset.mem_sdiff.mp wd).2
    have tA : t∈A := by
      by_contra p
      exact wi t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,p⟩) ht.1
    have L : w∈leavesAt G Finset.univ t := mem_leavesAt.mpr ⟨Finset.mem_univ _,ht.1,fun u _ => ht.2 u⟩
    rcases Finset.mem_union.mp tA with h|h
    · rcases Finset.mem_union.mp h with h|h
      · have ntx : t≠x := fun e => wA (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_clipClosed.mpr (Or.inr (e ▸ ht.1.symm)))))
        have e := (mem_clipClosed.mp h).resolve_left ntx
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨t,Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr e,mem_supportVertices.mpr ⟨w,ht⟩⟩,L⟩))
      · have nty : t≠y := fun e => wA (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_clipClosed.mpr (Or.inr (e ▸ ht.1.symm)))))
        have e := (mem_clipClosed.mp h).resolve_left nty
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨t,Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr e,mem_supportVertices.mpr ⟨w,ht⟩⟩,L⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,h,L⟩)
  have short (z : V) (hz : z∈supportVertices G) : (F (N z)).card≤3 := by
    have H (w : V) (hw : w∈N z) : (leavesAt G Finset.univ w).card≤1 := by
      obtain ⟨n,s⟩ := Finset.mem_inter.mp hw
      by_contra! h
      have K : (leavesAt G Finset.univ w).card=2 := by have P := hTwo w; omega
      have V : z∈N w := Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr (mem_fractionalNeighbors.mp n).symm,hz⟩
      have c := Finset.card_pos.mpr ⟨z,V⟩
      have Q := hNo w s K
      change (N w).card=0 at Q
      omega
    calc
      _ ≤ ∑ t∈N z,(leavesAt G Finset.univ t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t∈N z,(1:ℕ) := Finset.sum_le_sum H
      _ ≤ 3 := by simpa using hDeg z hz
  have Fs : (F S).card≤16 := by
    calc
      _ ≤ ∑ t∈S,(leavesAt G Finset.univ t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t∈S,(2:ℕ) := Finset.sum_le_sum (fun t _ => hTwo t)
      _ ≤ 16 := by simp; omega
  have P := Finset.card_le_card E
  have Q := Finset.card_union_le (F (N x)∪F (N y)) (F S)
  have R := Finset.card_union_le (F (N x)) (F (N y))
  have U := short x xs
  have W := short y ys
  change (isolatedOn G (Finset.univ \ A)).card≤22
  omega

#print axioms matching_isolated_of_connected_delete_is_leaf
#print axioms matching_survival_delete_preconnected
#print axioms matching_survival_delete_isolates

end HTTrees.Exterior
