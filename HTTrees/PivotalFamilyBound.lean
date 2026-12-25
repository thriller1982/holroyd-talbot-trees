module

public import HTTrees.PivotalReduction
public import HTTrees.PivotalFourPositions
public import HTTrees.PivotalTrace

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

/-- Iterate the one-coordinate probability-preserving reduction down to four
coordinates, where the complete set of possibilities is explicit. -/
theorem pivotal_trace_bound {P U : Finset (Finset ℕ)} {r v : ℕ} (hr : 3≤r)
    (hv0 : 4≤v) (hv : v ≤ 2*r-2)
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (r+(r-1)))
    {G : ℚ⟦X⟧} (hG : CoeffNN G)
    (hcoeff : ∀ j ≤ r, coeff j (shiftedNormalized P (r+(r-1)))=coeff j G)
    (hsmooth : ∀ j ≤ r, SmoothNN (differentialE (2*(j : ℚ)) G))
    (hU : U⊆(Finset.range v).powerset) (hup : UpwardIn (Finset.range v) U)
    (hsU : ShiftedFaces U) (h2 : TwoIntersecting U) :
    traceFamilyMass P r (r-1) v U ≤
      max (phi r (2*r-1) (X^2*shiftedNormalized P (2*r-1)))
        (phi r (2*r-1) (pivotalFour*shiftedNormalized P (2*r-1))) := by
  induction v using Nat.strong_induction_on generalizing U with
  | ind v ih =>
    by_cases h : v=4
    · subst v
      exact pivotalFourPositions_bound hr hd hs he hU hsU h2
    · have hV : v-1+1=v := by omega
      obtain ⟨W,hW,hWu,hsW,hW₂,H⟩ :=
        pivotal_trace_reduction (v:=v-1) (by omega) (by omega) hd hs he hG hcoeff hsmooth
          (by rwa [hV]) (by rwa [hV]) hsU h2
      rw [hV] at H
      exact H.trans (ih (v-1) (by omega) (by omega) (by omega) hW hWu hsW hW₂)

theorem pivotal_traceFamily_box (A : Finset (Finset ℕ)) (v : ℕ) :
    dominatingTraceFamily A v⊆(Finset.range v).powerset := by
  intro S hS
  exact Finset.mem_powerset.mpr (mem_dominatingTraceFamily.mp hS).1

/-- The probability bound for an arbitrary shifted two-intersecting family
in a shifted complex of extension depth 2r−1. -/
theorem pivotal_family_bound {P A : Finset (Finset ℕ)} {r : ℕ} (hr : 3≤r)
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (r+(r-1)))
    {G : ℚ⟦X⟧} (hG : CoeffNN G)
    (hcoeff : ∀ j ≤ r, coeff j (shiftedNormalized P (r+(r-1)))=coeff j G)
    (hsmooth : ∀ j ≤ r, SmoothNN (differentialE (2*(j : ℚ)) G))
    (hA : A⊆P) (hsA : ShiftedFaces A) (hA₂ : TwoIntersecting A) (hAr : ∀ S∈A,S.card=r) :
    (A.card : ℚ)≤max (phi r (2*r-1) (X^2*shiftedNormalized P (2*r-1)))
      (phi r (2*r-1) (pivotalFour*shiftedNormalized P (2*r-1))) := by
  let v := 2*r-2
  let U := dominatingTraceFamily A v
  have Hcard : (A.card : ℚ) ≤ traceFamilyMass P r (r-1) v U := by
    rw [traceFamilyMass_as_count]
    exact_mod_cast Finset.card_le_card (show A⊆_ from fun S hS =>
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA hS,hAr S hS⟩,
        cappedTrace_mem_dominatingTraceFamily hS (by dsimp [v]; omega)⟩)
  have hU₂ : TwoIntersecting U := dominatingTraceFamily_twoIntersecting hsA hA₂ hAr
  exact Hcard.trans (pivotal_trace_bound hr (by dsimp [v]; omega) le_rfl hd hs he hG hcoeff hsmooth
    (pivotal_traceFamily_box A v) (fun S hS T hST hT => dominatingTraceFamily_upward A v hS hST hT)
    (dominatingTraceFamily_shifted A v) hU₂)

#print axioms pivotal_family_bound

end HTTrees
