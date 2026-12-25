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
theorem j2_raw_near_normalized {G : SimpleGraph (Fin n)} (hG : G.IsTree) {k : ℕ} (hk : 60≤k)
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
    ∃ t : ℚ, (0≤t ∧ t≤1) ∧
      (Module.finrank ℚ ↥(x⊔transitionV F v a):ℚ)≤j2QuotaS G v k t+ε ∧
      (w:ℚ)≤j2QuotaD G v k (1-t)+ε := by
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset (Fin n)).erase v
  let l := branchOrderedNeighbors hG v
  let A := ExteriorAmbient.forestImage G J a
  let B := ExteriorAmbient.forestKernel G J a
  let DH := ExteriorAmbient.forestKernel G H a
  let ε := (2/1000000)*c1P G (k+2)
  obtain ⟨XJ,AJ,BJ,HD,depth,hLJ,E1,E2,E3⟩ :=
    j2_ambient_data hG hk hn hm v a exJ₀ exJ exH exB
  obtain ⟨hx,hy,hw,hv⟩ := transition_space_memberships hF v a
  obtain ⟨_,_,hcross,_⟩ := transition_wedge_relations hF hI v a
  have sup_le_kernel : transitionX F v a ⊔ transitionV F v a ≤ DH.rational.piece (k+1) := by
    apply sup_le
    · exact hx.trans (image_le_kernel (fun _ hz => contraction_mem_degreeSpace G H a _ hz)
        (contraction_sq_eq_zero a))
    · exact hv.trans (inf_le_inf (degreeSpace_mono G (fun x hx => let ⟨h0,h1,h2⟩ := mem_outsideClosed.mp hx
          Finset.mem_erase.mpr ⟨h1,h0⟩) (k+1)) le_rfl)
  obtain ⟨t,t0,t1,T,TW⟩ := DH.atomic_near_cross_cut DH (by omega : 0<k+1)
    (by omega : 0<k+2) (by omega) (by simpa only [show k+1+(k+2)-1=2*k+2 by omega] using HD)
    (by simpa only [show k+1+(k+2)-1=2*k+2 by omega] using HD) sup_le_kernel hw hcross
  have KB (E : Finset (Fin n)) (hex : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (forestSpan G E)) (b c : ℕ) (hbc : b+c=2*k+2) (s : ℚ) :
      (ExteriorAmbient.forestKernel G E a).atomicCutMass b c s =
        atomicQuotaMass (forestH G E (2*(k:ℤ)+3)) b c s := by
    rw [ExteriorAmbient.atomicCutMass,hbc,second_start_kernel_norm _ _ _ _ hex,
      show ((2*k+2+1:ℕ):ℤ)=2*(k:ℤ)+3 by omega]
  have ED (s : ℚ) : DH.atomicCutMass (k+2) k s=j2QuotaD G v k s :=
    KB H exH _ _ (by omega) _
  have ES (s : ℚ) : DH.atomicCutMass (k+1) (k+1) s=j2QuotaS G v k s :=
    KB H exH _ _ (by omega) _
  have S (s : ℚ) : DH.atomicCutMass (k+1) (k+2-1) s=j2QuotaS G v k s := by
    rw [show k+2-1=k+1 by omega, ES]
  have D (s : ℚ) : DH.atomicCutMass (k+2) (k+1-1) s=j2QuotaD G v k s := by
    rw [show k+1-1=k by omega, ED]
  have H3 : DH.cutError (k+1) (k+2-1)≤ε := by
    simpa only [show k+2-1=k+1 by omega] using E3
  have H2 : DH.cutError (k+2) (k+1-1)≤ε := by
    simpa only [show k+1-1=k by omega] using E2
  refine ⟨t,⟨t0,t1⟩,?_,?_⟩
  · calc
      _ ≤ DH.atomicCutMass (k+1) (k+2-1) t+DH.cutError (k+1) (k+2-1) := T
      _ ≤ DH.atomicCutMass (k+1) (k+2-1) t+ε := add_le_add_right H3 _
      _ = j2QuotaS G v k t+ε := congrArg (· + ε) (S t)
  · calc
      _ ≤ DH.atomicCutMass (k+2) (k+1-1) (1-t)+DH.cutError (k+2) (k+1-1) := TW
      _ ≤ DH.atomicCutMass (k+2) (k+1-1) (1-t)+ε := add_le_add_right H2 _
      _ = j2QuotaD G v k (1-t)+ε := congrArg (· + ε) (D (1-t))

#print axioms j2_raw_near_normalized
end HTTrees.Exterior
