module

public import HTTrees.RootedTreeLevels
public import HTTrees.ForestStarGraph
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Children in the orientation by distance from the root. -/
noncomputable def upperNeighbors (G : SimpleGraph V) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => G.Adj v u ∧ G.dist r v + 1 = G.dist r u

theorem mem_upperNeighbors {r v u : V} :
    u ∈ upperNeighbors G r v ↔ G.Adj v u ∧ G.dist r v + 1 = G.dist r u := by
  classical
  simp [upperNeighbors]

/-- A vertex and its immediate children induce a star (possibly a singleton). -/
theorem upperNeighbors_star (hG : G.IsTree) {r v : V} :
    StarDomain G (insert v (upperNeighbors G r v)) v := by
  refine ⟨Finset.mem_insert_self _ _,?_,?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp ((Finset.mem_erase.mp hy).2) with H | H
    · exact False.elim ((Finset.mem_erase.mp hy).1 H)
    · exact (mem_upperNeighbors.mp H).1
  · intro a ha b hb hab
    obtain ⟨hna,ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hnb,hb⟩ := Finset.mem_erase.mp hb
    have H₁ := (mem_upperNeighbors (G:=G) (r:=r) (v:=v) (u:=a)).mp
      ((Finset.mem_insert.mp ha).resolve_left hna)
    have H₂ := (mem_upperNeighbors (G:=G) (r:=r) (v:=v) (u:=b)).mp
      ((Finset.mem_insert.mp hb).resolve_left hnb)
    exact hG.dist_ne_of_adj r hab (H₁.2.symm.trans H₂.2)

/-- Children of a vertex two below a deepest vertex have no descendants
beyond their own immediate children. -/
theorem children_are_star_or_leaf (hG : G.IsTree) {r x v : V}
    (hv : v ∈ upperNeighbors G r x) (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2) :
    StarDomain G (insert v (upperNeighbors G r v)) v ∧
      ∀ u ∈ upperNeighbors G r v, ∀ w, G.Adj w u → w = v := by
  refine ⟨upperNeighbors_star hG,?_⟩
  intro u hu w hw
  by_contra hne
  obtain ⟨hvu,hdu⟩ := mem_upperNeighbors.mp hu
  have := other_neighbor_level hG hvu hdu hw hne
  have H := (mem_upperNeighbors.mp hv).2
  have HW := hmax w
  omega

/-- A last-level star or singleton branch has exactly one possible
edge to the rest of the tree: from its center back to the parent. -/
theorem deepest_star_boundary (hG : G.IsTree) {r x v : V}
    (hv : v ∈ upperNeighbors G r x) (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2)
    {u w : V} (hu : u ∈ insert v (upperNeighbors G r v))
    (hw : w ∉ insert v (upperNeighbors G r v)) (hwu : G.Adj w u) :
    u = v ∧ w = x := by
  rcases Finset.mem_insert.mp hu with H | H
  · subst u
    refine ⟨rfl,?_⟩
    by_contra hn
    obtain ⟨he,hd⟩ := mem_upperNeighbors.mp hv
    have H := other_neighbor_level hG he hd hwu hn
    exact hw (Finset.mem_insert_of_mem (mem_upperNeighbors.mpr ⟨hwu.symm,H.symm⟩))
  · have H' := (children_are_star_or_leaf hG hv hmax).2 u H w hwu
    exact False.elim (hw (H' ▸ Finset.mem_insert_self _ _))

/-- Distinct children of the same parent have no common vertices
in their immediate stars. -/
theorem disjoint_child_stars (hG : G.IsTree) {r x v w : V}
    (hv : v ∈ upperNeighbors G r x) (hw : w ∈ upperNeighbors G r x)
    (hne : v ≠ w) :
    Disjoint (insert v (upperNeighbors G r v)) (insert w (upperNeighbors G r w)) := by
  obtain ⟨_,hdv⟩ := mem_upperNeighbors.mp hv
  obtain ⟨_,hdw⟩ := mem_upperNeighbors.mp hw
  refine Finset.disjoint_left.mpr ?_
  intro u hu hu'
  rcases Finset.mem_insert.mp hu with H | H <;> rcases Finset.mem_insert.mp hu' with J | J
  · exact hne (H.symm.trans J)
  · have hd := (mem_upperNeighbors.mp J).2
    rw [H] at hd
    omega
  · have hd := (mem_upperNeighbors.mp H).2
    rw [J] at hd
    omega
  · obtain ⟨hv',hdv'⟩ := mem_upperNeighbors.mp H
    obtain ⟨hw',hdw'⟩ := mem_upperNeighbors.mp J
    have hr : u ≠ r := by
      intro he
      simp [he] at hdv'
    obtain ⟨t,_,ht⟩ := existsUnique_lowerNeighbor hG hr
    exact hne ((ht v ⟨hv',hdv'⟩).trans (ht w ⟨hw',hdw'⟩).symm)

/-- The immediate stars around a vertex two below a deepest vertex
split the two deletion branches. This holds also for singleton arms. -/
theorem deepest_star_attachment (hG : G.IsTree) {r x z : V}
    (hz : G.Adj z x) (hd : G.dist r z + 1 = G.dist r x)
    (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2) :
    let S := upperNeighbors G r x
    let B := S.biUnion (upperNeighbors G r)
    let A := S ∪ B
    let J := Finset.univ \ insert x A
    z ∈ J ∧ Finset.univ.erase x = A ∪ J ∧
      outsideClosed G Finset.univ x = B ∪ (J.erase z) ∧
      Disjoint A J ∧ (∀ u ∈ A, ∀ w ∈ J, ¬ G.Adj u w) := by
  classical
  let S := upperNeighbors G r x
  let B := S.biUnion (upperNeighbors G r)
  let A := S ∪ B
  let J := Finset.univ \ insert x A
  change z ∈ J ∧ Finset.univ.erase x = A ∪ J ∧
    outsideClosed G Finset.univ x = B ∪ (J.erase z) ∧ Disjoint A J ∧
    (∀ u ∈ A, ∀ w ∈ J, ¬ G.Adj u w)
  have memJ (u : V) : u ∈ J ↔ u ≠ x ∧ u ∉ A := by simp [J]
  have levS {u : V} (hu : u ∈ S) : G.dist r u = G.dist r x + 1 :=
    (mem_upperNeighbors.mp hu).2.symm
  have levB {u : V} (hu : u ∈ B) : G.dist r u = G.dist r x + 2 := by
    obtain ⟨v,hv,hu⟩ := Finset.mem_biUnion.mp hu
    have H := (mem_upperNeighbors.mp hu).2
    have K := levS hv
    omega
  have levA {u : V} (hu : u ∈ A) : G.dist r x < G.dist r u := by
    rcases Finset.mem_union.mp hu with H | H
    · have := levS H
      omega
    · have := levB H
      omega
  have hax : x ∉ A := fun h => (Nat.lt_irrefl _) (levA h)
  have hzJ : z ∈ J := (memJ z).2 ⟨hz.ne,fun h => by have := levA h; omega⟩
  refine ⟨hzJ,?_,?_,Finset.disjoint_left.mpr (fun u hu hu' => (memJ u).1 hu' |>.2 hu),?_⟩
  · ext u
    rw [Finset.mem_erase,Finset.mem_union,memJ]
    simp only [Finset.mem_univ,and_true]
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun ha => ⟨h,ha⟩),
      fun h => h.elim (fun ha he => hax (he ▸ ha)) And.left⟩
  · ext u
    rw [mem_outsideClosed,Finset.mem_union,Finset.mem_erase,memJ]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hne,hno⟩
      by_cases h : u ∈ B
      · exact Or.inl h
      · exact Or.inr ⟨fun he => hno (he.symm ▸ hz.symm),hne,fun ha => by
          rcases Finset.mem_union.mp ha with hu | hu
          · exact hno (mem_upperNeighbors.mp hu).1
          · exact h hu⟩
    · rintro (hb | ⟨huz,hux,huA⟩)
      · have hb' := levB hb
        refine ⟨fun e => by rw [e] at hb'; omega,fun he => ?_⟩
        rcases hG.dist_eq_dist_add_one_of_adj r he with H | H <;> omega
      · refine ⟨hux,fun hxu => ?_⟩
        have hLevel := other_neighbor_level hG hz hd hxu.symm huz
        exact huA (Finset.mem_union_left _ (mem_upperNeighbors.mpr ⟨hxu,hLevel.symm⟩))
  · intro u hu w hw hn
    obtain ⟨v,hv,huv⟩ : ∃ v ∈ S, u ∈ insert v (upperNeighbors G r v) := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact ⟨u,hu,Finset.mem_insert_self _ _⟩
      · obtain ⟨v,hv,hu⟩ := Finset.mem_biUnion.mp hu
        exact ⟨v,hv,Finset.mem_insert_of_mem hu⟩
    have hw' := (memJ w).1 hw
    have hwv : w ∉ insert v (upperNeighbors G r v) := by
      intro hh
      apply hw'.2
      rcases Finset.mem_insert.mp hh with hh | hh
      · exact Finset.mem_union_left _ (hh.symm ▸ hv)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,hv,hh⟩)
    exact hw'.1 (deepest_star_boundary hG hv hmax huv hwv hn.symm).2

/-- A vertex at distance at least three guarantees the deepest-leaf
setup has two successive ancestors and a parent of the higher one. -/
theorem exists_deepest_star_chain (hG : G.IsTree) {r t : V} (ht : 3 ≤ G.dist r t) :
    ∃ x z v u, G.Adj z x ∧ G.dist r z + 1 = G.dist r x ∧
      v ∈ upperNeighbors G r x ∧ u ∈ upperNeighbors G r v ∧
      ∀ w, G.dist r w ≤ G.dist r x + 2 := by
  obtain ⟨u,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) (G.dist r)
    ⟨r, Finset.mem_univ _⟩
  have H (w : V) : G.dist r w ≤ G.dist r u := hmax w (Finset.mem_univ _)
  have ht' := H t
  have hu : u ≠ r := by
    intro he
    rw [he,SimpleGraph.dist_self] at ht'
    omega
  obtain ⟨v,⟨hvu,hdv⟩,_⟩ := existsUnique_lowerNeighbor hG hu
  have hv : v ≠ r := by
    intro he
    rw [he,SimpleGraph.dist_self] at hdv
    omega
  obtain ⟨x,⟨hxv,hdx⟩,_⟩ := existsUnique_lowerNeighbor hG hv
  have hx : x ≠ r := by
    intro he
    rw [he,SimpleGraph.dist_self] at hdx
    omega
  obtain ⟨z,⟨hz,hdz⟩,_⟩ := existsUnique_lowerNeighbor hG hx
  refine ⟨x,z,v,u,hz,hdz,mem_upperNeighbors.mpr ⟨hxv,hdx⟩,
    mem_upperNeighbors.mpr ⟨hvu,hdv⟩,fun w => ?_⟩
  have := H w
  omega

/-- Distinct star branches cannot have cross edges. -/
theorem nonadjacent_child_stars (hG : G.IsTree) {r x v w : V}
    (hv : v ∈ upperNeighbors G r x) (hw : w ∈ upperNeighbors G r x)
    (hne : v ≠ w) (hmax : ∀ t, G.dist r t ≤ G.dist r x + 2)
    {a b : V} (ha : a ∈ insert v (upperNeighbors G r v))
    (hb : b ∈ insert w (upperNeighbors G r w)) : ¬ G.Adj a b := by
  intro hab
  have hb' : b ∉ insert v (upperNeighbors G r v) := fun h =>
    Finset.disjoint_left.mp (disjoint_child_stars hG hv hw hne) h hb
  have H := (deepest_star_boundary hG hv hmax ha hb' hab.symm).2
  rcases Finset.mem_insert.mp hb with E | E
  · have K := (mem_upperNeighbors.mp hw).2
    rw [← E,H] at K
    omega
  · have K := (mem_upperNeighbors.mp E).2
    have L := (mem_upperNeighbors.mp hw).2
    rw [H] at K
    omega

#print axioms upperNeighbors_star
#print axioms children_are_star_or_leaf
#print axioms deepest_star_boundary
#print axioms disjoint_child_stars
#print axioms deepest_star_attachment
#print axioms exists_deepest_star_chain
#print axioms nonadjacent_child_stars

end HTTrees
