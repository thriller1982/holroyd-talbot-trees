module

public import HTTrees.TreeJ2CutAssembly
public import HTTrees.TreeJ2RawProfile

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

variable {n : ℕ}

set_option maxHeartbeats 900000 in
/-- All four J2 cuts collected for a protected-support addition. Exactness
hypotheses refer only to the actual induced domains used by the cuts. -/
theorem j2_ambient_data {G : SimpleGraph (Fin n)} (hG : G.IsTree) {k : ℕ} (hk : 60≤k)
    (hn : 4*(k+2)≤n) (hm : MinRankOn G Finset.univ (2*k+4))
    (v : Fin n) [DecidableEq (BranchIndex G v)] (a : Fin n→ℚ)
    (exJ₀ : ExactOn (contraction a) (forestSpan G (outsideClosed G Finset.univ v)))
    (exJ : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G (outsideClosed G Finset.univ v)))
    (exH : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G (Finset.univ.erase v)))
    (exB : ∀ E ∈ branchDeletingDomains G (Finset.univ.erase v) (branchOrderedNeighbors hG v),
      ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
        (forestSpan G E)) :
    let J := outsideClosed G Finset.univ v
    let H := (Finset.univ : Finset (Fin n)).erase v
    let l := branchOrderedNeighbors hG v
    let A := ExteriorAmbient.forestImage G J a
    let B := ExteriorAmbient.forestKernel G J a
    let DH := ExteriorAmbient.forestKernel G H a
    let ε := (2/1000000)*c1P G (k+2)
    ExactAt (contraction a) (degreeSpace G J (k+1)) (degreeSpace G J (k+2)) ∧
      A.HasDepth (2*k+2) ∧ B.HasDepth (2*k+2) ∧ DH.HasDepth (2*k+2) ∧
      (∀ E∈branchDeletingDomains G H l, (transitionBranchAmbient G a false E).HasDepth (2*k+2)) ∧
      H \ l.toFinset=J ∧ B.cutError (k+1) (k+1)≤ε ∧
      DH.cutError (k+2) k≤ε ∧ DH.cutError (k+1) (k+1)≤ε := by
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset (Fin n)).erase v
  let l := branchOrderedNeighbors hG v
  let A := ExteriorAmbient.forestImage G J a
  let B := ExteriorAmbient.forestKernel G J a
  let DH := ExteriorAmbient.forestKernel G H a
  let ε := (2/1000000)*c1P G (k+2)
  have MJ : MinRankOn G J (2*k+3) := by simpa [J] using hm.outsideClosed (Finset.mem_univ v)
  have MH : MinRankOn G H (2*k+3) := by simpa [H] using hm.erase v
  have MB (E) (hE : E∈branchDeletingDomains G H l) : MinRankOn G E (2*k+3) := by
    simpa only [show 2*k+4-1=2*k+3 by omega] using branchOrderedDomains_minRank hG v hm hE
  have XJ : ExactAt (contraction a) (degreeSpace G J (k+1)) (degreeSpace G J (k+2)) :=
    fun w hw => exact_at_degree_of_exact_forestSpan exJ₀ (mem_cycleSpace.mp hw).1 (mem_cycleSpace.mp hw).2
  have AJ : A.HasDepth (2*k+2) := by
    simpa only [show 2*k+3-1=2*k+2 by omega] using
      ExteriorAmbient.forestImage_depth_of_exact hG.isAcyclic MJ (by omega) a exJ
  have BJ : B.HasDepth (2*k+2) := by
    simpa only [show 2*k+3-1=2*k+2 by omega] using
      ExteriorAmbient.forestKernel_depth_of_exact hG.isAcyclic (by omega) MJ a exJ
  have HD : DH.HasDepth (2*k+2) := by
    simpa only [show 2*k+3-1=2*k+2 by omega] using
      ExteriorAmbient.forestKernel_depth_of_exact hG.isAcyclic (by omega) MH a exH
  have depth (E) (hE : E∈branchDeletingDomains G H l) :
      (transitionBranchAmbient G a false E).HasDepth (2*k+2) := by
    simpa only [transitionBranchAmbient,ite_false,Bool.false_eq_true,show 2*k+3-1=2*k+2 by omega] using
      ExteriorAmbient.forestKernel_depth_of_exact hG.isAcyclic (by omega) (MB E hE) a (exB E hE)
  have hLJ : H \ l.toFinset=J := erase_sdiff_branchOrderedNeighbors hG v
  have ebound (E : Finset (Fin n)) (p q : ℕ) (hpq : p+q=2*k+2)
      (hex : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
        (forestSpan G E)) : (ExteriorAmbient.forestKernel G E a).cutError p q≤ε := by
    have Hm : IsAdmissible G Finset.univ (2*((k+2:ℕ):ℤ)) := by
      change MinRankOn G Finset.univ (2*((k+2:ℕ):ℤ)).toNat
      simpa only [show (2*((k+2:ℕ):ℤ)).toNat=2*k+4 by omega] using hm
    exact forest_j2_cutError_bound hG.isAcyclic (by omega) Hm (by simpa) (by omega) a hex
  have E1 := ebound J (k+1) (k+1) (by omega) exJ
  have E2 := ebound H (k+2) k (by omega) exH
  have E3 := ebound H (k+1) (k+1) (by omega) exH
  exact ⟨XJ,AJ,BJ,HD,depth,hLJ,E1,E2,E3⟩

#print axioms j2_ambient_data
end HTTrees.Exterior
