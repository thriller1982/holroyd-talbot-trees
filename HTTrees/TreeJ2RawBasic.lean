module

public import HTTrees.TreeJ2RawYW
public import HTTrees.TreeJ2RawIntersection

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

variable {n : ℕ}

set_option maxHeartbeats 900000 in
/-- All four J2 cuts collected for a protected-support addition. Exactness
hypotheses refer only to the actual induced domains used by the cuts. -/
theorem j2_raw_basic_normalized {G : SimpleGraph (Fin n)} (hG : G.IsTree) {k : ℕ} (hk : 60≤k)
    (hn : 4*(k+2)≤n) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset (Fin n))} (hF : ∀ s∈F, s∈degreeFaces G Finset.univ (k+2))
    (hI : Intersecting F) (v : Fin n) [DecidableEq (BranchIndex G v)] (a : Fin n→ℚ)
    (exJ₀ : ExactOn (contraction a) (forestSpan G (outsideClosed G Finset.univ v)))
    (exJ : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G (outsideClosed G Finset.univ v)))
    (exH : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G (Finset.univ.erase v)))
    (exB : ∀ E ∈ branchDeletingDomains G (Finset.univ.erase v) (branchOrderedNeighbors hG v),
      ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
        (forestSpan G E)) :
    let y := Module.finrank ℚ ↥(transitionY F v a)
    let w := Module.finrank ℚ ↥(transitionW F v a)
    let z := Module.finrank ℚ ↥(transitionV F v a)
    let u := transitionX₀ G Finset.univ F v a k
    let x := transitionX F v a
    let ε := (2/1000000)*c1P G (k+2)
    ∃ c h : ℚ, (0≤c ∧ c≤1) ∧ (0≤h ∧ h≤1) ∧
      (y:ℚ)≤j2QuotaA G v k c ∧ (w:ℚ)≤j2QuotaD G v k (1-c) ∧
      (Module.finrank ℚ ↥(u⊔transitionV F v a):ℚ)≤j2QuotaB G v k h+ε ∧
      (Module.finrank ℚ ↥(u⊓transitionV F v a):ℚ)≤j2QuotaB G v k (1-h) ∧
      (w:ℚ)≤j2QuotaD G v k (1-h)+ε := by
  obtain ⟨c,hc,Y,W⟩ := j2_raw_yw_normalized hG hk hn hm hF hI v a exJ₀ exJ exH exB
  obtain ⟨h,hh,U,I,W0⟩ := j2_raw_intersection_normalized hG hk hn hm hF hI v a exJ₀ exJ exH exB
  exact ⟨c,h,hc,hh,Y,W,U,I,W0⟩

#print axioms j2_raw_basic_normalized

end HTTrees.Exterior
