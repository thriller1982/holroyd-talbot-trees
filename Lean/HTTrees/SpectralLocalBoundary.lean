module

public import HTTrees.SpectralLocalBound
public import HTTrees.SpectralOneIntersection

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- At the equal-rank endpoint, complement and one-intersection
averages replace the interior corrected spectral operator. -/
theorem spectral_cross_family_odds_boundary (U : Finset V) {k : ℕ} (hU : U.card=2*k) (hk : 0<k)
    (A H J : Finset (Finset V))
    (hA : A⊆U.powersetCard k) (hH : H⊆U.powersetCard k) (hJ : J⊆U.powersetCard (k+1))
    (a_lt : A.card<(U.powersetCard k).card) (h_lt : H.card<(U.powersetCard k).card)
    (j_lt : J.card<(U.powersetCard (k+1)).card)
    (hcH : ∀ a∈A, ∀ b∈H, ¬Disjoint a b)
    (hcJ : ∀ a∈A, ∀ b∈J, 2≤(a∩b).card)
    (lam : ℝ) (hlam : 0≤lam) :
    odds ((A.card:ℝ)/(U.powersetCard k).card) *
      (odds ((H.card:ℝ)/(U.powersetCard k).card)+lam*odds ((J.card:ℝ)/(U.powersetCard (k+1)).card)) ≤
      1+lam := by
  let D := U.powersetCard k
  let E := U.powersetCard (k+1)
  let f := familyIndicator A
  let a := avgOn D f
  have ea : a=(A.card:ℝ)/D.card := avgOn_familyIndicator D A hA
  rw [← ea]
  by_cases ez : a=0
  · rw [ez]
    simp [odds]
    linarith
  have ap : 0<a := by rw [ea]; exact lt_of_le_of_ne (by positivity) (fun h => ez (ea.trans h.symm))
  have au : a<1 := by
    rw [ea,div_lt_one (by exact_mod_cast (show 0<D.card by dsimp [D]; omega))]
    exact_mod_cast a_lt
  let R (B C : Finset V) := Disjoint B C
  let S (B C : Finset V) := (B∩C).card=1
  let F := relationAverage D R f
  let G := relationAverage D S f
  have cntR : ∀ B∈D, (D.filter (R B)).card=1 := by
    intro B hB
    obtain ⟨hbU,hb⟩ := Finset.mem_powersetCard.mp hB
    change ((U.powersetCard k).filter (Disjoint B)).card=1
    rw [← sliceDisjoint_filter,Finset.card_powersetCard,Finset.card_sdiff_of_subset hbU,hb,hU,
      show 2*k-k=k by omega,Nat.choose_self]
  have revR : ∀ B∈D, (D.filter (R · B)).card=1 := by
    intro B hB
    simpa only [R, disjoint_comm (b:=B)] using cntR B hB
  have cntS : ∀ B∈E, (D.filter (S B)).card=k+1 := by
    intro B hB
    obtain ⟨hbU,hb⟩ := Finset.mem_powersetCard.mp hB
    change ((U.powersetCard k).filter (fun C=>(B∩C).card=1)).card=k+1
    rw [one_intersection_slice_card U B k hbU (by omega),hb]
  have revS : ∀ C∈D, (E.filter (S · C)).card=k := by
    intro C hC
    obtain ⟨hcU,hc⟩ := Finset.mem_powersetCard.mp hC
    change ((U.powersetCard (k+1)).filter (fun B=>(B∩C).card=1)).card=k
    have Hs := one_intersection_slice_card U C (k+1) hcU (by omega)
    rw [hc] at Hs
    simpa only [Finset.inter_comm (s₁:=C)] using Hs
  have mF : avgOn D F=a := relationAverage_mean D D R 1 1 cntR revR (by decide) f
  have mG : avgOn E G=a := relationAverage_mean D E S (k+1) k cntS revS hk f
  have vF : varianceOn D F≤varianceOn D f := relationAverage_variance D D R 1 1 cntR revR (by decide) f
  have vG : varianceOn E G≤varianceOn D f := relationAverage_variance D E S (k+1) k cntS revS hk f
  have hF (B : Finset V) (hB : B∈H) : F B=0 := by
    unfold F relationAverage avgOn
    rw [Finset.sum_eq_zero,zero_div]
    intro C hC
    obtain ⟨_,hdis⟩ := Finset.mem_filter.mp hC
    exact ite_eq_right fun hCa=> hcH C hCa B hB (Disjoint.symm hdis)
  have hG (B : Finset V) (hB : B∈J) : G B=0 := by
    unfold G relationAverage avgOn
    rw [Finset.sum_eq_zero,zero_div]
    intro C hC
    obtain ⟨_,hdis⟩ := Finset.mem_filter.mp hC
    change (B∩C).card=1 at hdis
    rw [Finset.inter_comm] at hdis
    exact ite_eq_right fun hCa=> (not_le_of_gt (show (C∩B).card<2 by omega)) (hcJ C hCa B hB)
  have bF := variance_lower_of_zero_set hH h_lt F hF
  have bG := variance_lower_of_zero_set hJ j_lt G hG
  rw [mF] at bF
  rw [mG] at bG
  have sv := add_le_add vF (mul_le_mul_of_nonneg_left vG hlam)
  rw [show varianceOn D f=a*(1-a) from varianceOn_familyIndicator D A] at sv
  apply odds_combined_spectral ap au hlam bF bG
  convert sv using 1; ring

#print axioms spectral_cross_family_odds_boundary
end HTTrees
