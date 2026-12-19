module

public import HTTrees.ExteriorConcentration

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

theorem forest_full_support_nonboundary_maximal {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) (D : Finset V) (ha : ∀ x∈D, a x≠0) {r : ℕ} {w : E L V}
    (hw : w∈degreeSpace G D r) (hz : contraction a w=0)
    (hne : ¬∃ z∈degreeSpace G D (r+1), contraction a z=w) :
    ∃ B, MaximalIn G D B ∧ B.card=r := by
  classical
  induction D using Finset.strongInduction generalizing r w with
  | H D ih =>
    by_cases hD : D.Nonempty
    · rcases forest_domain_leaf_or_isolated hG hD with ⟨x,hx,hi⟩ | ⟨leaf,hl,v,hv,hadj,huniq⟩
      · exact False.elim (hne (contraction_exact_degree_of_isolated G D hx hi a (ha x hx) hw hz))
      · have hliq : leaf ∈ D.erase v := Finset.mem_erase.mpr ⟨hadj.ne, hl⟩
        have hiso (y : V) (hy : y ∈ D.erase v) : ¬ G.Adj leaf y :=
          fun he => (Finset.mem_erase.mp hy).1 (huniq y (Finset.mem_erase.mp hy).2 he)
        cases r with
        | zero =>
          have hvw : coordinate L v w=0 := contraction_degree_zero G D _ hw
          have hw' := degreeSpace_mem_erase_of_coordinate_zero G D v 0 hw hvw
          obtain ⟨s,hs,h⟩ := contraction_exact_degree_of_isolated G (D.erase v) hliq hiso a (ha leaf hl) hw' hz
          exact False.elim (hne ⟨s,degreeSpace_mono G (Finset.erase_subset _ _) _ hs,h⟩)
        | succ k =>
          let C := outsideClosed G D v
          have hCsub : C⊆D := fun _ h => (mem_outsideClosed.mp h).1
          have hC : C⊂D := Finset.ssubset_iff_subset_ne.mpr
            ⟨hCsub,fun e => (mem_outsideClosed.mp (show v∈C from e ▸ hv)).2.1 rfl⟩
          have hcw := coordinate_mem_outsideClosed G D v k hw
          have hcz : contraction a (coordinate L v w)=0 := by
            have H := coordinate_anticomm_contraction v a w
            rwa [hz,map_zero,eq_comm,neg_eq_zero] at H
          have hcn : ¬∃ z∈degreeSpace G C (k+1), contraction a z=coordinate L v w := by
            rintro ⟨z,hz',h⟩
            exact hne (boundary_of_projected_boundary a hv hliq hiso (ha leaf hl) hw hz hz' h)
          obtain ⟨B,hB,hk⟩ := ih C hC (fun x hx => ha x (hCsub hx)) hcw hcz hcn
          obtain ⟨hb,hc⟩ := extend_maximalIn_outsideClosed hv hB
          exact ⟨insert v B,hb,hc.trans (congrArg (·+1) hk)⟩
    · have hE := Finset.not_nonempty_iff_eq_empty.mp hD
      subst D
      have hr : r=0 := by
        by_contra h
        have H : w=0 := by simpa [degreeSpace,degreeFaces_empty,h,faceSpan] using hw
        exact hne ⟨0,Submodule.zero_mem _,by simp [H]⟩
      exact ⟨∅,⟨by simp,by simp [Independent],by simp⟩,by simp [hr]⟩

/-- A nonzero homology class yields an independent set of its degree
dominating the support. No fixed-mask tensor decomposition is required
for the existence statement: use the exactness implication at each zero. -/
theorem forest_nonboundary_has_support_dominator {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) (D : Finset V) {r : ℕ} {w : E L V}
    (hw : w∈degreeSpace G D r) (hz : contraction a w=0)
    (hne : ¬∃ z∈degreeSpace G D (r+1), contraction a z=w) :
    ∃ B, B⊆D ∧ Independent G B ∧ B.card=r ∧
      ∀ x∈D, a x≠0 → x∈B ∨ ∃ y∈B, G.Adj y x := by
  classical
  induction D using Finset.strongInduction generalizing r w with
  | H D ih =>
    by_cases hA : ∀ x∈D, a x≠0
    · obtain ⟨B,hB,hcard⟩ := forest_full_support_nonboundary_maximal hG a D hA hw hz hne
      refine ⟨B,hB.1,hB.2.1,hcard,?_⟩
      intro x hx _
      by_cases h : x∈B
      · exact Or.inl h
      · obtain ⟨y,hy,hxy⟩ := hB.2.2 x hx h
        exact Or.inr ⟨y,hy,hxy.symm⟩
    · push_neg at hA
      obtain ⟨v,hv,hav⟩ := hA
      by_cases hdel : ∀ x∈degreeSpace G (D.erase v) r, contraction a x=0 →
        ∃ z∈degreeSpace G (D.erase v) (r+1), contraction a z=x
      · have Hlink : ¬ (∀ k, r=k+1 → ∀ x∈degreeSpace G (outsideClosed G D v) k,
          contraction a x=0 → ∃ z∈degreeSpace G (outsideClosed G D v) (k+1), contraction a z=x) :=
          fun H => hne (exact_of_deletion_and_closed a hv r hdel H hw hz)
        push_neg at Hlink
        obtain ⟨k,hk,u,hu,hzu,hnz⟩ := Hlink
        let C := outsideClosed G D v
        have HC : C⊂D := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun _ h => (mem_outsideClosed.mp h).1,
            fun e => (mem_outsideClosed.mp (show v∈C from e ▸ hv)).2.1 rfl⟩
        have Hne : ¬∃ z∈degreeSpace G C (k+1), contraction a z=u := by
          rintro ⟨z,hz,h⟩
          exact hnz z hz h
        obtain ⟨B,hB,hBI,hcard,hdom⟩ := ih C HC hu hzu Hne
        have hnB : v∉B := fun h => (mem_outsideClosed.mp (hB h)).2.1 rfl
        refine ⟨insert v B,Finset.insert_subset_iff.mpr ⟨hv,hB.trans HC.le⟩,
          independent_insert_iff.mpr ⟨hBI,fun y hy => (mem_outsideClosed.mp (hB hy)).2.2⟩,
          by rw [Finset.card_insert_of_notMem hnB,hcard,hk],?_⟩
        intro x hx hax
        by_cases h : G.Adj v x
        · exact Or.inr ⟨v,Finset.mem_insert_self _ _,h⟩
        · have hneV : x≠v := fun e => hax (e ▸ hav)
          have hC : x∈C := mem_outsideClosed.mpr ⟨hx,hneV,h⟩
          rcases hdom x hC hax with h | ⟨y,hy,hyx⟩
          · exact Or.inl (Finset.mem_insert_of_mem h)
          · exact Or.inr ⟨y,Finset.mem_insert_of_mem hy,hyx⟩
      · push_neg at hdel
        obtain ⟨x,hx,hzx,hnz⟩ := hdel
        have Hne : ¬∃ z∈degreeSpace G (D.erase v) (r+1), contraction a z=x := by
          rintro ⟨z,hz,h⟩
          exact hnz z hz h
        obtain ⟨B,hB,hBI,hcard,hdom⟩ := ih (D.erase v) (Finset.erase_ssubset hv) hx hzx Hne
        exact ⟨B,hB.trans (Finset.erase_subset ..),hBI,hcard,
          fun x hx hax => hdom x (Finset.mem_erase.mpr ⟨fun h => hax (h ▸ hav),hx⟩) hax⟩

#print axioms forest_nonboundary_has_support_dominator

end HTTrees.Exterior
