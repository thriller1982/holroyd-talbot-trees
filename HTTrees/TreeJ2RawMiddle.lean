module

public import HTTrees.TreeJ2CutAssembly
public import HTTrees.TreeJ2AmbientData

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

variable {n : ℕ}

set_option maxHeartbeats 900000 in
/-- All four J2 cuts collected for a protected-support addition. Exactness
hypotheses refer only to the actual induced domains used by the cuts. -/
theorem j2_raw_middle_normalized {G : SimpleGraph (Fin n)} (hG : G.IsTree) {k : ℕ} (hk : 60≤k)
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
    ∃ s : ℚ, (0≤s ∧ s≤1) ∧
      (Module.finrank ℚ u:ℚ)≤j2QuotaB G v k s ∧
      ((Module.finrank ℚ x-Module.finrank ℚ u:ℕ):ℚ)≤j2QuotaC G v k (branchOrderedNeighbors hG v) s ∧
      (z:ℚ)≤j2QuotaB G v k (1-s) := by
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset (Fin n)).erase v
  let l := branchOrderedNeighbors hG v
  let A := ExteriorAmbient.forestImage G J a
  let B := ExteriorAmbient.forestKernel G J a
  let DH := ExteriorAmbient.forestKernel G H a
  let ε := (2/1000000)*c1P G (k+2)
  obtain ⟨XJ,AJ,BJ,HD,depth,hLJ,E1,E2,E3⟩ :=
    j2_ambient_data hG hk hn hm v a exJ₀ exJ exH exB
  obtain ⟨s,hs,S0,S1,SV⟩ :=
    exterior_transition_atomic_middle_cut (by omega) hF hI v a (by omega) false l hLJ
      (Or.inr XJ) (by simp) (by simp) AJ BJ depth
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
  have EAB (s : ℚ) : A.atomicCutMass (k+1) (k+1) s=j2QuotaB G v k s :=
    JA _ _ (by omega) _
  have EB (s : ℚ) : B.atomicCutMass (k+1) (k+1) s=j2QuotaB G v k s :=
    KB J exJ _ _ (by omega) _
  have ED (s : ℚ) : DH.atomicCutMass (k+2) k s=j2QuotaD G v k s :=
    KB H exH _ _ (by omega) _
  have ES (s : ℚ) : DH.atomicCutMass (k+1) (k+1) s=j2QuotaS G v k s :=
    KB H exH _ _ (by omega) _
  have EC : ((branchDeletingDomains G H l).map (fun E =>
      (transitionBranchAmbient G a false E).atomicCutMass k (k+2) s)).sum=j2QuotaC G v k l s := by
    unfold j2QuotaC
    apply congrArg List.sum
    apply List.map_congr_left
    intro E hE
    exact KB E (exB E hE) _ _ (by omega) _
  change _ ≤ A.atomicCutMass (k+1) (k+1) s at S0
  change _ ≤ B.atomicCutMass (k+1) (k+1) (1-s) at SV
  rw [EAB] at S0
  rw [EB] at SV
  rw [EC] at S1
  exact ⟨s,⟨hs.bounds.1,hs.bounds.2⟩,S0,S1,SV⟩

#print axioms j2_raw_middle_normalized
end HTTrees.Exterior
