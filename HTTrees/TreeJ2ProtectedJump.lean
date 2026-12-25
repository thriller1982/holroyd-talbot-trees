module

public import HTTrees.TreeJ2JumpGraph
public import HTTrees.TreeJ2RawCuts

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

theorem protected_jump_raw_profile {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    {p q x y : Fin n} (hpq : SupportEdge G Finset.univ p q x y)
    (sx : LeafStable F p x) (sy : LeafStable F q y)
    (C : Finset (Fin n)) (v : Fin n) (hv : v∉C) (hx : x∈C) (hy : y∈C)
    (hjump : familyContractionRank F (supportCovector C)<
      familyContractionRank F (supportCovector (insert v C))) :
    J2RawProfile hG F v (supportCovector C) k := by
  classical
  have ⟨hvp,hvq⟩ := protected_jump_is_not_support hv hx hy sx sy hjump
  have hvx : v≠x := fun e => hv (e ▸ hx)
  have hvy : v≠y := fun e => hv (e ▸ hy)
  have hAx : supportCovector (L:=ℚ) C x≠0 := by simp [supportCovector,hx]
  have hAy : supportCovector (L:=ℚ) C y≠0 := by simp [supportCovector,hy]
  have ⟨exJ₀,exJ⟩ := protected_domain_exact_pair
    (hpq.outsideClosed (Finset.mem_univ v) hvx hvy) (supportCovector C) hAx hAy
  have ⟨_,exH⟩ := protected_domain_exact_pair
    (Or.inl (protected_pair_deleted_vertex hpq hvx hvy)) (supportCovector C) hAx hAy
  have Hrange : InRange G (k+2) := ⟨by omega,fun A hA => by
    rw [show 2*(k+2)=2*k+4 by omega]
    exact hm A (maximalIn_univ_iff.mpr hA)⟩
  have Hn := IsTree_four_mul_le_card hG Hrange
  have HF : ∀ s∈F, s∈degreeFaces G Finset.univ (k+2) :=
    fun s hs => mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hF s hs).2,(hF s hs).1⟩
  refine j2_raw_cuts hG hk (by simpa using Hn) hm HF hI v (supportCovector C) exJ₀ exJ exH ?_
  intro E hE
  exact (protected_domain_exact_pair (protected_pair_at_ordered_branch hG hpq hvp hvq hE)
    (supportCovector C) hAx hAy).2

#print axioms protected_jump_raw_profile

end HTTrees.Exterior
