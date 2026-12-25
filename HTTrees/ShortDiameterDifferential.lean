module

public import HTTrees.DepthTwoCases
public import HTTrees.LargeDiameterDifferential
public import HTTrees.ForestInductionBasics

@[expose] public section

namespace HTTrees.ForestAnalytic

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [DecidableEq V] [Fintype V] in
theorem tree_walk_length_eq_dist (hG : G.IsTree) {r t : V} {p : G.Walk r t}
    (hp : p.IsPath) : p.length = G.dist r t := by
  obtain ⟨q,hq,hq'⟩ := hG.connected.exists_path_of_dist r t
  have H := (hG.isAcyclic.subsingleton_path r t).elim (⟨p,hp⟩ : G.Path r t) ⟨q,hq⟩
  exact (congrArg (fun p : G.Path r t => p.val.length) H).trans hq'

/-- The first vertex of any longest path in a tree is a leaf. -/
theorem leaf_of_diam_endpoint (hG : G.IsTree) {r t v : V}
    (hv : G.Adj r v) (ht : ∀ a b, G.dist a b ≤ G.dist r t) :
    ∀ w, G.Adj r w → w = v := by
  classical
  obtain ⟨p,hp,hl⟩ := hG.connected.exists_path_of_dist r t
  have H (w : V) (hw : G.Adj r w) : w ∈ p.support := by
    by_contra hn
    have H := tree_walk_length_eq_dist hG (hp.cons hn (h:=hw.symm))
    rw [SimpleGraph.Walk.length_cons,hl] at H
    have := ht w t
    omega
  intro w hw
  exact (hG.isAcyclic.eq_snd_of_adj_start hp hw (H w hw)).trans
    (hG.isAcyclic.eq_snd_of_adj_start hp hv (H v hv)).symm

theorem diameter_three_differential (hG : G.IsTree) (hc : ForestCoefficientComparison G)
    {r t : V} (ht : G.dist r t = 3) (hd : ∀ a b, G.dist a b ≤ 3)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ u : ℤ, IsAdmissible G E u →
      SmoothNN (differentialE ((E.card : ℚ)-u) (forestH G E u))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) := by
  classical
  obtain ⟨x,z,v,u,hz,hdz,hvx,huv,hmax⟩ :=
    exists_deepest_star_chain hG (r:=r) (t:=t) (by omega)
  rcases depthTwo_cases hG hc hz hdz hmax ⟨v,hvx,⟨u,huv⟩⟩ hm IH with H | H
  · exact H
  · have hLx : G.dist r x = 1 := by
      have h := hmax t
      have hvL := (mem_upperNeighbors.mp hvx).2
      have huL := (mem_upperNeighbors.mp huv).2
      have K := hd r u
      omega
    have hzr : z = r := by
      have h : G.dist r z = 0 := by omega
      exact ((hG.connected.dist_eq_zero_iff).mp h).symm
    subst z
    have hrLeaf := leaf_of_diam_endpoint hG (t:=t) hz (by intro a b; rw [ht]; exact hd a b)
    obtain ⟨a,c,d,hac,hx,ha,hc'⟩ := H
    have haX : a ∈ upperNeighbors G r x := by rw [hx]; simp
    have hcX : c ∈ upperNeighbors G r x := by rw [hx]; simp
    let arm := deepest_leaf_arm hG hcX hc' hmax
    have haL := (mem_upperNeighbors.mp haX).2
    have hcL := (mem_upperNeighbors.mp hcX).2
    have hdC : d ∈ upperNeighbors G r c := by rw [hc']; simp
    have hdL := (mem_upperNeighbors.mp hdC).2
    have har : a ≠ r := fun e => by rw [e,SimpleGraph.dist_self] at haL; omega
    have had : a ≠ d := fun e => by rw [e] at haL; omega
    have hrc : r ≠ c := fun e => by rw [← e,SimpleGraph.dist_self] at hcL; omega
    have hrd : r ≠ d := fun e => by rw [← e,SimpleGraph.dist_self] at hdL; omega
    exact leafArm_differential_of_two_parent_leaves hG.isAcyclic hc arm hm
      (a:=r) (b:=a) (by simp [hrc,hrd]) (by simp [hac,had])
      hz (mem_upperNeighbors.mp haX).1.symm har.symm (fun w _ => hrLeaf w)
      (fun w _ => only_parent_of_no_children hG haX ha w)
      (fun E hED hEc k hk => IH E (Finset.ssubset_iff_subset_ne.mpr
        ⟨hED,fun e => by rw [e] at hEc; omega⟩) k hk)

/-- A nonempty tree of diameter at most two has a center adjacent
to every other vertex. -/
theorem exists_star_center_of_diameter_two (hG : G.IsTree)
    (hd : ∀ a b, G.dist a b ≤ 2) :
    ∃ v, StarDomain G Finset.univ v := by
  classical
  have H (v : V) (hv : ∀ w, w ≠ v → G.Adj v w) : StarDomain G Finset.univ v := by
    refine ⟨Finset.mem_univ _,fun w hw => hv w (Finset.mem_erase.mp hw).1,?_⟩
    intro a ha b hb he
    have H₁ := SimpleGraph.dist_eq_one_iff_adj.mpr (hv a (Finset.mem_erase.mp ha).1)
    have H₂ := SimpleGraph.dist_eq_one_iff_adj.mpr (hv b (Finset.mem_erase.mp hb).1)
    exact hG.dist_ne_of_adj v he (H₁.trans H₂.symm)
  by_cases h : ∃ r t, G.dist r t = 2
  · obtain ⟨r,t,ht⟩ := h
    obtain ⟨v,⟨hvt,hdv⟩,_⟩ := existsUnique_lowerNeighbor hG (r:=r) (v:=t)
      (fun he => by rw [he,SimpleGraph.dist_self] at ht; omega)
    have hv : G.Adj r v := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
    have hLeaf := leaf_of_diam_endpoint hG (t:=t) hv (by intro a b; rw [ht]; exact hd a b)
    refine ⟨v,H v ?_⟩
    intro w hne
    by_cases hw : w = r
    · exact hw.symm ▸ hv.symm
    · have hpos := hG.connected.pos_dist_of_ne (Ne.symm hw)
      have hw₁ : G.dist r w ≠ 1 := fun e => hne (hLeaf w (SimpleGraph.dist_eq_one_iff_adj.mp e))
      have hw₂ := hd r w
      obtain ⟨u,⟨huw,hdu⟩,_⟩ := existsUnique_lowerNeighbor hG hw
      have huv := hLeaf u (SimpleGraph.dist_eq_one_iff_adj.mp (by omega))
      exact huv ▸ huw
  · obtain ⟨v⟩ := hG.connected.nonempty
    refine ⟨v,H v ?_⟩
    intro w hw
    have hp := hG.connected.pos_dist_of_ne (Ne.symm hw)
    have hl := hd v w
    exact SimpleGraph.dist_eq_one_iff_adj.mp (by have H : G.dist v w ≠ 2 := fun e => h ⟨v,w,e⟩; omega)

theorem conditional_tree_differential (hG : G.IsTree) (hc : ForestCoefficientComparison G)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ u : ℤ, IsAdmissible G E u →
      SmoothNN (differentialE ((E.card : ℚ)-u) (forestH G E u))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) := by
  classical
  by_cases h4 : ∃ r t, 4 ≤ G.dist r t
  · obtain ⟨r,t,h4⟩ := h4
    exact large_diameter_differential hG hc h4 hm IH
  · by_cases h3 : ∃ r t, G.dist r t = 3
    · obtain ⟨r,t,h3⟩ := h3
      exact diameter_three_differential hG hc h3
        (fun a b => by have H : ¬ 4 ≤ G.dist a b := fun e => h4 ⟨a,b,e⟩; omega) hm IH
    · obtain ⟨v,hv⟩ := exists_star_center_of_diameter_two hG
        (fun a b => by have H : ¬ 4 ≤ G.dist a b := fun e => h4 ⟨a,b,e⟩; have H' : G.dist a b ≠ 3 := fun e => h3 ⟨a,b,e⟩; omega)
      by_cases hn : (Finset.univ.erase v).Nonempty
      · have hs : MaximalIn G Finset.univ {v} := by
          refine ⟨Finset.subset_univ _,?_,?_⟩
          · intro a ha b hb hne
            change a ∈ ({v} : Finset V) at ha
            change b ∈ ({v} : Finset V) at hb
            exact False.elim (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
          · intro u hu hnu
            exact ⟨v,by simp,(hv.centre_adj u
              (Finset.mem_erase.mpr ⟨fun e => hnu (by simp [e]),hu⟩)).symm⟩
        have hM := hm _ hs
        simp only [Finset.card_singleton] at hM
        exact StarDomain.differential hG.isAcyclic hv hn (by omega)
      · have hIso (u : V) (_ : u ∈ Finset.univ) : ¬ G.Adj v u := by
          intro he
          exact hn ⟨u,Finset.mem_erase.mpr ⟨he.ne.symm,Finset.mem_univ _⟩⟩
        exact differential_of_isolated (Finset.mem_univ v) hIso hm (fun E hED hEc k hk =>
          IH E (Finset.ssubset_iff_subset_ne.mpr ⟨hED,fun e => by rw [e] at hEc; omega⟩) k hk)

#print axioms diameter_three_differential
#print axioms exists_star_center_of_diameter_two
#print axioms conditional_tree_differential

end HTTrees.ForestAnalytic
