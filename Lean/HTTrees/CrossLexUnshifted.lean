module

public import HTTrees.CrossLexQuota

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem one_le_inter_card_iff_notDisjoint {A B : Finset ℕ} :
    1≤(A∩B).card ↔ ¬Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty,← Finset.card_eq_zero]
  omega

/-- The cross-lex bound for families not initially shifted. -/
theorem crossLex_count {P Q X Y : Finset (Finset ℕ)} {k b : ℕ}
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b))
    (hX : X⊆P) (hY : Y⊆Q) (hrX : ∀ A∈X,A.card=k) (hrY : ∀ B∈Y,B.card=b)
    (hCross : ∀ A∈X,∀ B∈Y,¬Disjoint A B) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (X.card : ℚ) ≤ quotaPrefixMass (shiftedNormalized P (k+b)) k b s ∧
      (Y.card : ℚ) ≤ quotaPrefixMass (shiftedNormalized Q (k+b)) b k (1-s) := by
  obtain ⟨U,V,hU,hV,hUc,hVc,hsU,hsV,hrU,hrV,hUV⟩ :=
    exists_shifted_cross_pair hsP hsQ hX hY hrX hrY
      (fun A hA B hB => one_le_inter_card_iff_notDisjoint.mpr (hCross A hA B hB))
  obtain ⟨s,h0,h1,HU,HV⟩ := shifted_crossLex_count hdP hsP heP hdQ hsQ heQ hU hV hsU hsV hrU hrV
    (fun A hA B hB => one_le_inter_card_iff_notDisjoint.mp (hUV A hA B hB))
  exact ⟨s,h0,h1,hUc ▸ HU,hVc ▸ HV⟩

#print axioms crossLex_count

end HTTrees
