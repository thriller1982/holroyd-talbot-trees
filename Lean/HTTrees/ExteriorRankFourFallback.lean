module

public import HTTrees.ExteriorSmallNearUniform
public import HTTrees.ContinuedRankFourCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem ExteriorAmbient.atomicCutMass_one_eq_finrank {n : ℕ} (A : ExteriorAmbient n)
    (k b : ℕ) :
    A.atomicCutMass k b 1 = (Module.finrank ℚ (A.rational.piece k) : ℚ) := by
  rw [ExteriorAmbient.atomicCutMass,atomicQuotaMass_one,ExteriorAmbient.normalization,
    quotaWeight_shiftedNormalized,
    covectorGradedFaces_rank_card A.extended A.extendedContract A.extendedGrade,
    ← A.scalar,finrank_scalarGroundSpan]

theorem ExteriorAmbient.finrank_le_atomicCutMass_one {n : ℕ} (A : ExteriorAmbient n)
    {k b : ℕ} {X : Submodule ℚ (E ℚ (Fin n))} (hX : X≤A.rational.piece k) :
    (Module.finrank ℚ X : ℚ)≤A.atomicCutMass k b 1 := by
  rw [A.atomicCutMass_one_eq_finrank]
  exact_mod_cast (show Module.finrank ℚ X≤Module.finrank ℚ (A.rational.piece k) from by
    rw [← rationalGradedFaces_card,← rationalGradedFaces_card]
    exact Finset.card_le_card (rationalGradedFaces_mono hX))

theorem atomicQuotaMass_rankThree_half_to_twoThirds {H : ℚ⟦X⟧} (hH : CoeffNN H) :
    atomicQuotaMass H 3 3 (1/2)+3*coeff 0 H+coeff 1 H≤atomicQuotaMass H 3 3 (2/3) := by
  have E : atomicQuotaMass H 3 3 (1/2)=quotaWeight H 2 3 := by
    rw [show (3:ℕ)=2+1 by decide,atomicQuotaMass_rec,if_pos (le_rfl : (1/2:ℚ)≤1/2),
      show 2*(1/2:ℚ)=1 by norm_num,atomicQuotaMass_one]
  have F : atomicQuotaMass H 3 3 (2/3)=quotaWeight H 2 3+atomicQuotaMass H 3 2 (1/3) := by
    rw [show (3:ℕ)=2+1 by decide,atomicQuotaMass_rec,if_neg (by norm_num : ¬(2/3:ℚ)≤1/2),
      show 2*(2/3:ℚ)-1=1/3 by norm_num]
  have G : atomicQuotaMass H 3 2 (1/4)=3*coeff 0 H+coeff 1 H := by
    conv_lhs =>
      rw [show (3:ℕ)=2+1 by decide,show (2:ℕ)=1+1 by decide,atomicQuotaMass_rec,
        if_pos (by norm_num : (1/4:ℚ)≤1/2),show 2*(1/4:ℚ)=1/2 by norm_num]
    rw [atomicQuotaMass_rec,if_pos (le_rfl : (1/2:ℚ)≤1/2),
      show 2*(1/2:ℚ)=1 by norm_num,atomicQuotaMass_one]
    norm_num [quotaWeight,phi,Finset.sum_range_succ,Nat.choose] <;> ring
  have K := atomicQuotaMass_mono hH 3 2 (show (1/4:ℚ)≤1/3 by norm_num)
  rw [G] at K
  linarith only [E,F,K]

theorem ExteriorAmbient.rankThree_fallback_cut {n : ℕ} (A : ExteriorAmbient n)
    (hn : 6≤n) (hd : A.HasDepth 6)
    (h0 : coeff 0 (A.normalization 6)=1) (h1 : 4≤coeff 1 (A.normalization 6))
    {s x : ℚ} (hs : s≤1/2) (hx : x≤A.atomicCutMass 3 3 s+5) :
    x≤A.atomicCutMass 3 3 (2/3) := by
  have E := atomicQuotaMass_rankThree_half_to_twoThirds (A.normalization_nonneg hn hd)
  have F := A.atomicCutMass_mono (p:=3) (q:=3) hn hd hs
  change A.atomicCutMass 3 3 (1/2)+3*coeff 0 (A.normalization 6)+coeff 1 (A.normalization 6)
    ≤A.atomicCutMass 3 3 (2/3) at E
  linarith only [E,F,h0,h1,hx]

#print axioms ExteriorAmbient.rankThree_fallback_cut
#print axioms ExteriorAmbient.finrank_le_atomicCutMass_one

end HTTrees.Exterior
