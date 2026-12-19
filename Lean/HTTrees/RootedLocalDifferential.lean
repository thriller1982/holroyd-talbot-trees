module

public import HTTrees.DeepestStarBranches
public import HTTrees.LeafArmDifferential
public import HTTrees.DoubleLeafDifferential

@[expose] public section

namespace HTTrees.ForestAnalytic

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem upperNeighbors_of_other_adj (hG : G.IsTree) {r x v w : V}
    (hv : v ∈ upperNeighbors G r x) (hw : G.Adj v w) (hne : w ≠ x) :
    w ∈ upperNeighbors G r v := by
  obtain ⟨he,hd⟩ := mem_upperNeighbors.mp hv
  exact mem_upperNeighbors.mpr ⟨hw,(other_neighbor_level hG he hd hw.symm hne).symm⟩

theorem only_parent_of_no_children (hG : G.IsTree) {r x v : V}
    (hv : v ∈ upperNeighbors G r x) (he : upperNeighbors G r v = ∅) :
    ∀ w, G.Adj v w → w = x := by
  intro w hw
  by_contra hn
  have H := upperNeighbors_of_other_adj hG hv hw hn
  simp [he] at H

theorem deepest_leaf_arm (hG : G.IsTree) {r x v u : V}
    (hv : v ∈ upperNeighbors G r x) (hu : upperNeighbors G r v = {u})
    (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2) :
    LeafArm G Finset.univ u v x := by
  obtain ⟨hxv,hdv⟩ := mem_upperNeighbors.mp hv
  have hu' : u ∈ upperNeighbors G r v := by rw [hu]; simp
  obtain ⟨hvu,hdu⟩ := mem_upperNeighbors.mp hu'
  refine ⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,hvu.symm,hxv.symm,?_,?_,?_⟩
  · intro H
    rw [H] at hdv
    omega
  · intro w _ hw
    exact (children_are_star_or_leaf hG hv hmax).2 u hu' w hw.symm
  · intro w _ hw
    by_cases h : w = x
    · exact Or.inr h
    · exact Or.inl (Finset.mem_singleton.mp (hu ▸ upperNeighbors_of_other_adj hG hv hw h))

/-- The two-or-more-direct-leaf branch at the deepest configuration.
The selected outward star may itself have one leaf or many. -/
theorem rooted_two_direct_differential (hG : G.IsTree) (hc : ForestCoefficientComparison G)
    {r x v w₁ w₂ : V} (hv : v ∈ upperNeighbors G r x)
    (hw₁ : w₁ ∈ upperNeighbors G r x) (hw₂ : w₂ ∈ upperNeighbors G r x)
    (hne : w₁ ≠ w₂) (hl₁ : upperNeighbors G r w₁ = ∅) (hl₂ : upperNeighbors G r w₂ = ∅)
    (hn : (upperNeighbors G r v).Nonempty)
    (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ t : ℤ, IsAdmissible G E t →
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) := by
  classical
  have Ih (E : Finset V) (hED : E ⊆ Finset.univ)
      (hEc : E.card < (Finset.univ : Finset V).card) (t : ℤ) (ht : IsAdmissible G E t) :
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t)) :=
    IH E (Finset.ssubset_iff_subset_ne.mpr ⟨hED,fun e => by rw [e] at hEc; omega⟩) t ht
  have h₁ := (mem_upperNeighbors.mp hw₁).1
  have h₂ := (mem_upperNeighbors.mp hw₂).1
  have hvx := (mem_upperNeighbors.mp hv).1
  have hlw₁ := only_parent_of_no_children hG hw₁ hl₁
  have hlw₂ := only_parent_of_no_children hG hw₂ hl₂
  have hne₁ : w₁ ≠ v := fun e => by have H := hn; rw [← e,hl₁] at H; simp at H
  have hne₂ : w₂ ≠ v := fun e => by have H := hn; rw [← e,hl₂] at H; simp at H
  have hLv := (mem_upperNeighbors.mp hv).2
  have hL₁ := (mem_upperNeighbors.mp hw₁).2
  have hL₂ := (mem_upperNeighbors.mp hw₂).2
  have hdepth {u : V} (hu : u ∈ upperNeighbors G r v) :
      G.dist r u = G.dist r x + 2 := by have H := (mem_upperNeighbors.mp hu).2; omega
  obtain ⟨u,hu⟩ := hn
  have hLu := hdepth hu
  have hu₁ : u ≠ w₁ := fun he => by rw [he] at hLu; omega
  have hu₂ : u ≠ w₂ := fun he => by rw [he] at hLu; omega
  have huv := (mem_upperNeighbors.mp hu).1.symm
  have huOnly := (children_are_star_or_leaf hG hv hmax).2 u hu
  by_cases he : (upperNeighbors G r v).card = 1
  · obtain ⟨u',hu'⟩ := Finset.card_eq_one.mp he
    have H := hu
    rw [hu'] at H
    obtain rfl := Finset.mem_singleton.mp H
    have arm := deepest_leaf_arm hG hv hu' hmax
    apply leafArm_differential_of_two_parent_leaves hG.isAcyclic hc arm hm
      (a:=w₁) (b:=w₂) _ _ h₁.symm h₂.symm hne
      (fun z _ => hlw₁ z) (fun z _ => hlw₂ z) Ih
    · simp [hne₁,hu₁.symm]
    · simp [hne₂,hu₂.symm]
  · have H : 1 < (upperNeighbors G r v).card := by
      have := Finset.card_pos.mpr (show (upperNeighbors G r v).Nonempty from ⟨u,hu⟩)
      omega
    obtain ⟨t,ht,htu⟩ : ∃ t ∈ upperNeighbors G r v, t ≠ u := by
      by_contra! hAll
      have HH : (upperNeighbors G r v).card ≤ 1 := Finset.card_le_one.mpr
        (fun a ha b hb => (hAll a ha).trans (hAll b hb).symm)
      omega
    have hLt := hdepth ht
    have ht₁ : t ≠ w₁ := fun e => by rw [e] at hLt; omega
    have htx : t ≠ x := fun e => by rw [e] at hLt; omega
    let pair : AdjacentLeafPair G Finset.univ u v w₁ x :=
      ⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,
        huv,h₁.symm,hvx.symm,hu₁,fun h => by rw [h] at hLu; omega,hne₁,
        fun z _ hz => huOnly z hz.symm,fun z _ => hlw₁ z⟩
    apply adjacentLeafPair_differential hG.isAcyclic hc pair hm (a:=t) _
      (mem_upperNeighbors.mp ht).1.symm _ Ih
    · simp [htu,ht₁,(mem_upperNeighbors.mp ht).1.ne.symm,htx]
    · intro y _ hy hyx z _ hyz
      exact (children_are_star_or_leaf hG hv hmax).2 y (upperNeighbors_of_other_adj hG hv hy hyx) z hyz.symm

/-- The direct-leaf branch with two separate pendant edges reduces
via the verified two-arm local contraction. -/
theorem rooted_two_short_arms_differential (hG : G.IsTree) (hc : ForestCoefficientComparison G)
    {r x v c u b w : V} (hv : v ∈ upperNeighbors G r x) (hc' : c ∈ upperNeighbors G r x)
    (hvc : v ≠ c) (hu : upperNeighbors G r v = {u}) (hb : upperNeighbors G r c = {b})
    (hw : w ∈ upperNeighbors G r x) (hwL : upperNeighbors G r w = ∅)
    (hmax : ∀ t, G.dist r t ≤ G.dist r x + 2)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ t : ℤ, IsAdmissible G E t →
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) := by
  classical
  have arm := deepest_leaf_arm hG hv hu hmax
  have arm' := deepest_leaf_arm hG hc' hb hmax
  have hdis := disjoint_child_stars hG hv hc' hvc
  have hu' : u ∈ upperNeighbors G r v := by rw [hu]; simp
  have hb' : b ∈ upperNeighbors G r c := by rw [hb]; simp
  have hLv := (mem_upperNeighbors.mp hv).2
  have hLc := (mem_upperNeighbors.mp hc').2
  have hLw := (mem_upperNeighbors.mp hw).2
  have hLu := (mem_upperNeighbors.mp hu').2
  have hLb := (mem_upperNeighbors.mp hb').2
  have hbv : b ≠ v := fun e => by rw [e] at hLb; omega
  have hcu : c ≠ u := fun e => by rw [← e] at hLu; omega
  have hbu : b ≠ u := fun e =>
    (Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem hu')
      (Finset.mem_insert_of_mem (e ▸ hb')))
  have hwu : w ≠ u := fun e => by rw [e] at hLw; omega
  have hwv : w ≠ v := fun e => by rw [e,hu] at hwL; simp at hwL
  have hcw : c ≠ w := fun e => by rw [← e,hb] at hwL; simp at hwL
  let J := ((Finset.univ : Finset V).erase v).erase u
  have hJ (t : V) (htv : t ≠ v) (htu : t ≠ u) : t ∈ J := by simp [J,htv,htu]
  let armJ : LeafArm G J b c x :=
    ⟨hJ b hbv hbu,hJ c hvc.symm hcu,hJ x arm.centre_adj.ne.symm arm.parent_ne_leaf,
      arm'.leaf_adj,arm'.centre_adj,arm'.parent_ne_leaf,
      fun t _ => arm'.leaf_only t (Finset.mem_univ _),
      fun t _ => arm'.centre_only t (Finset.mem_univ _)⟩
  have hxb : ¬ G.Adj x b := by
    intro he
    rcases hG.dist_eq_dist_add_one_of_adj r he with HH | HH <;> omega
  exact leafArm_differential_of_other_arm hG.isAcyclic hc arm hm (hJ w hwv hwu)
    (mem_upperNeighbors.mp hw).1.symm (fun t _ => only_parent_of_no_children hG hw hwL t)
    armJ hcw hxb (fun E hED hEc t ht =>
      IH E (Finset.ssubset_iff_subset_ne.mpr ⟨hED,fun e => by rw [e] at hEc; omega⟩) t ht)

#print axioms deepest_leaf_arm
#print axioms rooted_two_direct_differential
#print axioms rooted_two_short_arms_differential

end HTTrees.ForestAnalytic
