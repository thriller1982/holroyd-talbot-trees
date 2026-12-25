module

public import HTTrees.TreeAllRankAssembly
public import HTTrees.TreeStatementBridge
public import HTTrees.C1AllRankReplay
public import HTTrees.CertJ2R1All
public import HTTrees.CertJ7R1All
public import HTTrees.CertJ7R2All
public import HTTrees.CertJ7R3All
public import HTTrees.CertJ7R4All
public import HTTrees.CertJ7R5All
public import HTTrees.CertJ7R6All
public import HTTrees.SpectralFinalTests

@[expose] public section

namespace HTTrees

open Section8 Separation Exterior ForestAnalytic
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem j7_all_verified (i : Fin 6) :
    ∃ T : GridCover (Fin (.j7 : System).ncut) Witness,
      T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7) := by
  fin_cases i
  · exact ⟨CertJ7R1.nRootT,CertJ7R1.verified⟩
  · exact ⟨CertJ7R2.nRootT,CertJ7R2.verified⟩
  · exact ⟨CertJ7R3.nRootT,CertJ7R3.verified⟩
  · exact ⟨CertJ7R4.nRootT,CertJ7R4.verified⟩
  · exact ⟨CertJ7R5.nRootT,CertJ7R5.verified⟩
  · exact ⟨CertJ7R6.nRootT,CertJ7R6.verified⟩

/-- The non-strict Holroyd–Talbot maximum-star bound for finite trees,
including the boundary (2r = \mu(T)). -/
theorem holroydTalbot_trees {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 1≤r) (hm : 2*r≤mu G)
    {F : Finset (Finset V)} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r :=
  tree_maxStar_of_certificates c1_replay_rank_ge62 CertJ2R1.nRootT CertJ2R1.verified
    j7_all_verified spectral_g10_tests spectral_g11_tests hG hr hm hF hI


/-- The manuscript's original formulation: every eligible family is
bounded by the size of some full star. -/
theorem holroydTalbot_finiteTreeBound : FiniteTreeBound := by
  apply finiteTreeClaim_iff.mpr
  intro V _ _ _ G r F hG hr hm hF hI
  exact holroydTalbot_trees hG hr hm hF hI

/-- At least one full star attains the largest possible family size. -/
theorem holroydTalbot_optimalStar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 1≤r) (hm : 2*r≤mu G) :
    ∃ v : V, UniformIndependent G r (star G r v) ∧ Intersecting (star G r v) ∧
      ∀ F, UniformIndependent G r F → Intersecting F → F.card≤(star G r v).card := by
  letI : Nonempty V := hG.connected.nonempty
  exact optimalStar_of_cardBound (fun _ hF hI=>holroydTalbot_trees hG hr hm hF hI)

#print axioms holroydTalbot_finiteTreeBound
#print axioms holroydTalbot_optimalStar

#print axioms holroydTalbot_trees
end HTTrees
