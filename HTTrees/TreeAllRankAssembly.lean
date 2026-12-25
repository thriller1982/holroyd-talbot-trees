module

public import HTTrees.SpectralGraphFinish
public import HTTrees.TreeRanksThrough61

@[expose] public section

namespace HTTrees

open ExactCover Section8 Exterior ForestAnalytic Separation

/-- All-rank assembly. Only finite arithmetic replays remain as explicit
inputs: C1, the two Section 7 covers J2 and J7, and G10/G11. -/
theorem tree_maxStar_of_certificates
    (c1 : ∀ r : ℕ, 62≤r → c1ScalarRowReplay (min r 160)=true)
    (T₂ : GridCover (Fin (.j2 : System).ncut) Witness)
    (hT₂ : T₂.valid (certificateCheck .j2 0 atomColumns) (orderRequired .j2) (unitGrid .j2))
    (hT₇ : ∀ i : Fin 6, ∃ T : GridCover (Fin (.j7 : System).ncut) Witness,
      T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7))
    (test10 : SpectralG10Tests) (test11 : SpectralG11Tests)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 1≤r) (hm : 2*r≤mu G)
    {F : Finset (Finset V)} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r := by
  by_cases H : r≤61
  · exact rankLESixtyOne_le_maxStar hG hr H hm hF hI
  apply tree_range_transfer_from_fin (fun r => 62≤r) _ hG
    (inRange_iff.mpr ⟨hr,hm⟩) (by omega) hF hI
  intro n r G F ht hg hr hF hI
  have HN : 4*r≤n := by simpa only [Fintype.card_fin] using IsTree_four_mul_le_card ht hg
  have R : MinRankOn G Finset.univ (2*r) := fun A hA=>hg.2 A (maximalIn_univ_iff.mp hA)
  let root : Fin n := ⟨0,by omega⟩
  let k := r-2
  have E : k+2=r := by dsimp [k]; omega
  have S : k+1+1=r := by omega
  have hC := c1 r hr
  have Q := spectral_graph_G1 (s:=k+1) (by omega) ht root
    (by rwa [S]) (by rwa [S]) test10 test11
  have H := tree_no_counterexample_of_spectral (k:=k) (F:=F) ht (by omega) (by rwa [show 2*k+4=2*r by omega])
    (by rwa [E]) root T₂ hT₂ hT₇ (by simpa only [show k+1+1=k+2 by omega] using Q)
  rw [E] at H
  exact H hF hI

#print axioms tree_maxStar_of_certificates
end HTTrees
