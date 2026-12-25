module

public import HTTrees.ExteriorProjection
public import HTTrees.ForestReduction

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

/-- At a covector nonzero on the domain of a forest, the independence
complex is exact in every degree below the minimum maximal-set size. -/
theorem forest_full_support_exact_lt {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) (D : Finset V) (ha : ∀ x ∈ D, a x ≠ 0) {m r : ℕ}
    (hm : MinRankOn G D m) (hr : r < m) {w : E L V}
    (hw : w ∈ degreeSpace G D r) (hz : contraction a w = 0) :
    ∃ z ∈ degreeSpace G D (r + 1), contraction a z = w := by
  classical
  induction D using Finset.strongInduction generalizing m r w with
  | H D ih =>
    have hn : D.Nonempty := by
      by_contra he
      have hh := Finset.not_nonempty_iff_eq_empty.mp he
      subst D
      have he : MaximalIn G (∅ : Finset V) ∅ := by
        refine ⟨?_, ?_, ?_⟩
        · exact fun _ h => h
        · intro a ha'
          simp at ha'
        · intro a ha'
          simp at ha'
      have h := hm ∅ he
      simp only [Finset.card_empty] at h
      omega
    rcases forest_domain_leaf_or_isolated hG hn with ⟨x,hx,hi⟩ | ⟨leaf,hl,v,hv,hadj,huniq⟩
    · exact contraction_exact_degree_of_isolated G D hx hi a (ha x hx) hw hz
    · have hliq : leaf ∈ D.erase v := Finset.mem_erase.mpr ⟨hadj.ne, hl⟩
      have hiso (y : V) (hy : y ∈ D.erase v) : ¬ G.Adj leaf y :=
        fun he => (Finset.mem_erase.mp hy).1 (huniq y (Finset.mem_erase.mp hy).2 he)
      have finish {u : E L V} (hu : u ∈ degreeSpace G D r) (hcu : contraction a u = 0)
          (hvu : coordinate L v u = 0) :
          ∃ z ∈ degreeSpace G D (r + 1), contraction a z = u := by
        have hdel := degreeSpace_mem_erase_of_coordinate_zero G D v r hu hvu
        obtain ⟨z,hz₁,hz₂⟩ := contraction_exact_degree_of_isolated G (D.erase v) hliq hiso
          a (ha leaf hl) hdel hcu
        exact ⟨z, degreeSpace_mono G (Finset.erase_subset _ _) _ hz₁, hz₂⟩
      cases r with
      | zero => exact finish hw hz (contraction_degree_zero G D _ hw)
      | succ k =>
        let C := outsideClosed G D v
        have hcD (x : V) (hx : x ∈ C) : x ∈ D := (mem_outsideClosed.mp hx).1
        have hC : C ⊂ D := Finset.ssubset_iff_subset_ne.mpr
          ⟨hcD, fun e => (mem_outsideClosed.mp (show v ∈ C from e ▸ hv)).2.1 rfl⟩
        have hmem : coordinate L v w ∈ degreeSpace G C k := coordinate_mem_outsideClosed G D v k hw
        have hcycle : contraction a (coordinate L v w) = 0 := by
          have h := coordinate_anticomm_contraction v a w
          rw [hz, map_zero, eq_comm, neg_eq_zero] at h
          exact h
        obtain ⟨s,hs,hs'⟩ := ih C hC (fun x hx => ha x (hcD x hx))
          (hm.outsideClosed hv) (show k < m - 1 by omega) hmem hcycle
        let p := -(insertOperator L v s)
        have hp : p ∈ degreeSpace G D (k + 1 + 1) :=
          Submodule.neg_mem _ (insertOperator_mem_of_outsideClosed G D hv hs)
        have hpv : coordinate L v p = -s := by
          have h := coordinate_insert v s
          rw [coordinate_zero_of_outsideClosed G D v _ hs, map_zero, add_zero] at h
          rw [show p = -(insertOperator L v s) from rfl, map_neg, h]
        have hrem : w - contraction a p ∈ degreeSpace G D (k + 1) :=
          Submodule.sub_mem _ hw (contraction_mem_degreeSpace G D a (k + 1) hp)
        have hcyc : contraction a (w - contraction a p) = 0 := by
          rw [map_sub, hz, contraction_sq_eq_zero, sub_zero]
        have hcoord : coordinate L v (w - contraction a p) = 0 := by
          rw [map_sub, coordinate_anticomm_contraction, hpv, map_neg, neg_neg, hs', sub_self]
        obtain ⟨q,hq,hq'⟩ := finish hrem hcyc hcoord
        refine ⟨p + q, Submodule.add_mem _ hp hq, ?_⟩
        rw [map_add, hq']
        abel

#print axioms forest_full_support_exact_lt

end HTTrees.Exterior
