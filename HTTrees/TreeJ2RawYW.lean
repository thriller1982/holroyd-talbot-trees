module

public import HTTrees.TreeJ2CutAssembly
public import HTTrees.TreeJ2AmbientData

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

variable {n : ℕ}

set_option maxHeartbeats 100000 in
/-- All four J2 cuts collected for a protected-support addition. Exactness
hypotheses refer only to the actual induced domains used by the cuts. -/
theorem j2_raw_yw_normalized {G : SimpleGraph (Fin n)} (hG : G.IsTree) {k : ℕ} (hk : 60≤k)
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
    ∃ c : ℚ, (0≤c ∧ c≤1) ∧
      (Module.finrank ℚ ↥(transitionY F v a):ℚ)≤j2QuotaA G v k c ∧
      (Module.finrank ℚ ↥(transitionW F v a):ℚ)≤j2QuotaD G v k (1-c) := by
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset (Fin n)).erase v
  let l := branchOrderedNeighbors hG v
  let A := ExteriorAmbient.forestImage G J a
  let B := ExteriorAmbient.forestKernel G J a
  let DH := ExteriorAmbient.forestKernel G H a
  let ε := (2/1000000)*c1P G (k+2)
  obtain ⟨XJ,AJ,BJ,HD,depth,hLJ,E1,E2,E3⟩ :=
    j2_ambient_data hG hk hn hm v a exJ₀ exJ exH exB
  obtain ⟨c,hc,Y,W⟩ :=
    (exterior_transition_atomic_basic_cuts (by omega) hF hI v a (by omega) (Or.inr XJ) AJ BJ HD).1
  have JA (b c : ℕ) (hbc : b+c=2*k+2) (s : ℚ) :
      A.atomicCutMass b c s=atomicQuotaMass (forestH G J (2*(k:ℤ)+3)) b c s := by
    change (ExteriorAmbient.forestImage G J a).atomicCutMass b c s=_
    rw [ExteriorAmbient.atomicCutMass,hbc,ExteriorAmbient.forestImage_normalization_of_exact _ _ _ _ exJ,
      show ((2*k+2+1:ℕ):ℤ)=2*(k:ℤ)+3 by omega]
  have KB (E : Finset (Fin n)) (hex : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G E)) (b c : ℕ) (hbc : b+c=2*k+2) (s : ℚ) :
      (ExteriorAmbient.forestKernel G E a).atomicCutMass b c s =
        atomicQuotaMass (forestH G E (2*(k:ℤ)+3)) b c s := by
    rw [ExteriorAmbient.atomicCutMass,hbc,second_start_kernel_norm _ _ _ _ hex,
      show ((2*k+2+1:ℕ):ℤ)=2*(k:ℤ)+3 by omega]
  have EA (s : ℚ) : A.atomicCutMass k (k+2) s=j2QuotaA G v k s :=
    JA _ _ (by omega) _
  have ED (s : ℚ) : DH.atomicCutMass (k+2) k s=j2QuotaD G v k s :=
    KB H exH _ _ (by omega) _
  change (Module.finrank ℚ ↥(transitionY F v a):ℚ)≤A.atomicCutMass k (k+2) c at Y
  change (Module.finrank ℚ ↥(transitionW F v a):ℚ)≤DH.atomicCutMass (k+2) k (1-c) at W
  rw [EA] at Y
  rw [ED] at W
  exact ⟨c,⟨hc.bounds.1,hc.bounds.2⟩,Y,W⟩


#print axioms j2_raw_yw_normalized
end HTTrees.Exterior
