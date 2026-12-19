module

public import HTTrees.TreeTerminalSupportCounting

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_terminal_neighbors {s : V} (hs : s∈matchingTerminalSupports G) :
    ∃ y c, LeafAt G y s ∧ c∈matchingCore G ∧ G.Adj s c ∧
      y≠c ∧ ∀ z, G.Adj s z ↔ z=y ∨ z=c := by
  classical
  obtain ⟨_,hOne,c,hc,hNc⟩ := Finset.mem_filter.mp hs
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hOne
  have Y : y∈leavesAt G Finset.univ s := by rw [hy]; simp
  obtain ⟨_,adj,Uni⟩ := mem_leavesAt.mp Y
  have l : LeafAt G y s := ⟨adj,fun z hz => Uni z (Finset.mem_univ _) hz⟩
  have hYL := matching_leaves_mem.mpr ⟨s,l⟩
  have cNc : c∈fractionalNeighbors G s \ c1TreeLeaves G := by rw [hNc]; simp
  have aC := mem_fractionalNeighbors.mp (Finset.mem_sdiff.mp cNc).1
  refine ⟨y,c,l,hc,aC,fun h => (matching_core_mem.mp hc).2 (h ▸ hYL),?_⟩
  intro z
  constructor
  · intro h
    by_cases hz : z∈c1TreeLeaves G
    · obtain ⟨u,hu⟩ := matching_leaves_mem.mp hz
      have E := hu.2 s h.symm
      subst u
      have M : z∈leavesAt G Finset.univ s := mem_leavesAt.mpr ⟨Finset.mem_univ _,h.symm,fun w _ => hu.2 w⟩
      rw [hy] at M
      exact Or.inl (Finset.mem_singleton.mp M)
    · have M := Finset.mem_sdiff.mpr ⟨mem_fractionalNeighbors.mpr h,hz⟩
      rw [hNc] at M
      exact Or.inr (Finset.mem_singleton.mp M)
  · rintro (rfl|rfl)
    · exact adj.symm
    · exact aC

theorem matching_terminal_link_card {s : V} (hs : s∈matchingTerminalSupports G) :
    (outsideClosed G Finset.univ s).card+3=Fintype.card V := by
  classical
  obtain ⟨y,c,hy,_,hc,hne,H⟩ := matching_terminal_neighbors hs
  let D : Finset V := {s,y,c}
  have E : outsideClosed G Finset.univ s=Finset.univ \ D := by
    ext z
    simp [D,H]
  have U : D.card=3 := by
    rw [show D=insert s (insert y {c}) by rfl,Finset.card_insert_of_notMem (by simp [hy.1.ne.symm,hc.ne]),
      Finset.card_insert_of_notMem (by simp [hne]),Finset.card_singleton]
  simpa only [E,U,Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)

theorem matching_two_neighbor_moment_split {s y c : V} (hy : LeafAt G y s)
    (hc : G.Adj s c) (hneq : y≠c) (H : ∀ z, G.Adj s z ↔ z=y ∨ z=c)
    {r : ℕ} (p : 0<c1P G r) :
    c1D G r s+c1E G r s=c1T G r-c1E G r c := by
  classical
  let D : Finset V := Finset.univ
  let A := outsideClosed G D y
  let J := outsideClosed G D s
  let B := outsideClosed G D c
  let N := outsideClosed G A c
  let Z (S : Finset V) := independenceSeries G S (X : ℚ⟦X⟧)
  have noYC : ¬ G.Adj y c := fun h => hc.ne.symm (hy.2 c h)
  have adjY (z : V) : G.Adj y z ↔ z=s := ⟨hy.2 _,fun e => e.symm ▸ hy.1⟩
  have cA : c∈A := mem_outsideClosed.mpr ⟨Finset.mem_univ _,hneq.symm,noYC⟩
  have yB : y∈B := mem_outsideClosed.mpr ⟨Finset.mem_univ _,hneq,fun h => noYC h.symm⟩
  have iso : ∀ w∈B, ¬ G.Adj y w := by
    intro w hw h
    have e := hy.2 w h
    exact (mem_outsideClosed.mp hw).2.2 (e.symm ▸ hc.symm)
  have J' : A.erase c=J := by
    ext w
    simp [A,J,D,adjY,H]
    tauto
  have N' : B.erase y=N := by
    ext w
    simp only [B,N,A,D,Finset.mem_erase,mem_outsideClosed,Finset.mem_univ,true_and,adjY]
    have K : ¬ G.Adj c w → w≠s := fun h e => h (e.symm ▸ hc.symm)
    tauto
  have EA : Z A=Z J+X*Z N := by
    have E := independenceSeries_delete G A cA (X : ℚ⟦X⟧)
    rw [J'] at E
    exact E
  have EB : Z B=(1+X)*Z N := by
    have E := independenceSeries_isolated G B yB iso (X : ℚ⟦X⟧)
    rwa [N'] at E
  have normX : (X:ℚ⟦X⟧)*Z N*ForestAnalytic.toZ=Z B*(ForestAnalytic.toZ*ForestAnalytic.toZ) := by
    rw [EB]
    calc
      _ = ((1+X)*ForestAnalytic.toZ)*(Z N*ForestAnalytic.toZ) := by rw [toZ_cancel]; ring
      _ = _ := by ring
  have E : vertexMomentL G D y r X=vertexMomentL G D s r X+vertexMomentL G D c r (X*X) := by
    change coeff r (X*Z A*momentSubst X)=coeff r (X*Z J*momentSubst X)+coeff r (X*Z B*momentSubst (X*X))
    rw [EA,map_mul momentSubst,momentSubst_X,mul_add,add_mul,map_add]
    congr 1
    rw [mul_assoc X (X*Z N),normX,mul_assoc X (Z B)]
  have F := congrArg (fun q : ℚ => q/c1P G r) E
  rw [add_div] at F
  change c1D G r y=c1D G r s+c1E G r c at F
  have L := c1_leaf_d_second p hy
  linarith only [F,L]

#print axioms matching_terminal_link_card
#print axioms matching_two_neighbor_moment_split

end HTTrees.Exterior
