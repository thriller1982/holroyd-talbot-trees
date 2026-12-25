module

public import HTTrees.TreeJ2CutAssembly
public import HTTrees.TreeJ2RawBasic
public import HTTrees.TreeJ2RawMiddle
public import HTTrees.TreeJ2RawNear

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

variable {n : ℕ}

set_option maxHeartbeats 900000 in
/-- All four J2 cuts collected for a protected-support addition. Exactness
hypotheses refer only to the actual induced domains used by the cuts. -/
theorem j2_raw_cuts {G : SimpleGraph (Fin n)} (hG : G.IsTree) {k : ℕ} (hk : 60≤k)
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
    J2RawProfile hG F v a k := by
  obtain ⟨c,h,hc,hh,Y,W,U,I,W0⟩ :=
    j2_raw_basic_normalized hG hk hn hm hF hI v a exJ₀ exJ exH exB
  obtain ⟨s,hs,S0,S1,SV⟩ :=
    j2_raw_middle_normalized hG hk hn hm hF hI v a exJ₀ exJ exH exB
  obtain ⟨t,ht,T,TW⟩ :=
    j2_raw_near_normalized hG hk hn hm hF hI v a exJ₀ exJ exH exB
  exact ⟨c,s,h,t,hc,hs,hh,ht,Y,W,S0,S1,SV,U,I,W0,T,TW⟩

#print axioms j2_raw_cuts

end HTTrees.Exterior
