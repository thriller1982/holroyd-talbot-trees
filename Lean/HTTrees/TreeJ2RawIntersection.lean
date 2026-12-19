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
theorem j2_raw_intersection_normalized {G : SimpleGraph (Fin n)} (hG : G.IsTree) {k : ℕ} (hk : 60≤k)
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
    let U₀ := transitionX₀ G Finset.univ F v a k
    let V₀ := transitionV F v a
    let ε := (2/1000000)*c1P G (k+2)
    ∃ h : ℚ, (0≤h ∧ h≤1) ∧
      (Module.finrank ℚ ↥(U₀⊔V₀):ℚ)≤j2QuotaB G v k h+ε ∧
      (Module.finrank ℚ ↥(U₀⊓V₀):ℚ)≤j2QuotaB G v k (1-h) ∧
      (Module.finrank ℚ ↥(transitionW F v a):ℚ)≤j2QuotaD G v k (1-h)+ε := by
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset (Fin n)).erase v
  let l := branchOrderedNeighbors hG v
  let A := ExteriorAmbient.forestImage G J a
  let B := ExteriorAmbient.forestKernel G J a
  let DH := ExteriorAmbient.forestKernel G H a
  let ε := (2/1000000)*c1P G (k+2)
  obtain ⟨XJ,AJ,BJ,HD,depth,hLJ,E1,E2,E3⟩ :=
    j2_ambient_data hG hk hn hm v a exJ₀ exJ exH exB
  obtain ⟨h,h',hh,hh',lehh,U,I,W'⟩ :=
    (exterior_transition_atomic_basic_cuts (by omega) hF hI v a (by omega) (Or.inr XJ) AJ BJ HD).2.2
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
  have EAB (s : ℚ) : A.atomicCutMass (k+1) (k+1) s=j2QuotaB G v k s :=
    JA _ _ (by omega) _
  have EB (s : ℚ) : B.atomicCutMass (k+1) (k+1) s=j2QuotaB G v k s :=
    KB J exJ _ _ (by omega) _
  have ED (s : ℚ) : DH.atomicCutMass (k+2) k s=j2QuotaD G v k s :=
    KB H exH _ _ (by omega) _
  change _≤B.atomicCutMass (k+1) (k+1) h + max (B.cutError (k+1) (k+1)) (DH.cutError (k+2) k) at U
  change _≤A.atomicCutMass (k+1) (k+1) (1-h) at I
  change _≤DH.atomicCutMass (k+2) k (1-h') + max (B.cutError (k+1) (k+1)) (DH.cutError (k+2) k) at W'
  have EMax : max (B.cutError (k+1) (k+1)) (DH.cutError (k+2) k) ≤ ε := max_le E1 E2
  have WD := DH.atomicCutMass_mono (p:=k+2) (q:=k) (by omega) (by simpa only [show k+2+k=2*k+2 by omega] using HD)
  refine ⟨h,⟨hh.bounds.1,hh.bounds.2⟩,?_,?_,?_⟩
  · calc
      _ ≤ B.atomicCutMass (k+1) (k+1) h + max (B.cutError (k+1) (k+1)) (DH.cutError (k+2) k) := U
      _ ≤ B.atomicCutMass (k+1) (k+1) h + ε := add_le_add_right EMax _
      _ = j2QuotaB G v k h + ε := congrArg (· + ε) (EB h)
  · exact I.trans_eq (EAB (1-h))
  · calc
      _ ≤ DH.atomicCutMass (k+2) k (1-h') + max (B.cutError (k+1) (k+1)) (DH.cutError (k+2) k) := W'
      _ ≤ DH.atomicCutMass (k+2) k (1-h) + ε := add_le_add (WD (sub_le_sub_left lehh 1)) EMax
      _ = j2QuotaD G v k (1-h) + ε := congrArg (· + ε) (ED (1-h))

#print axioms j2_raw_intersection_normalized
end HTTrees.Exterior
