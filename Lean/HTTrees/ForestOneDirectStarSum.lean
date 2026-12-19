module

public import HTTrees.ForestArmWeights
public import HTTrees.ForestArmInteractions

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

private theorem coeffNN_star_extra (n : ℕ) :
    CoeffNN ((ArmKind.star n).U -
      (X-C (1/3)*X^2+C 2*X*C (ArmKind.star n).large)*(ArmKind.star n).R) := by
  by_cases hn : n=0
  · subst n
    simpa [ArmKind.large] using star_arm_base 0
  · have H := star_factor_nontrivial (n := n) (by omega)
    have hG := coeffNN_geom (by decide : 0 ≤ (1 : ℚ))
    have hdiff : CoeffNN (X*(geom 1^n-1)) := coeffNN_X.mul (coeffNN_geom_pow_sub_one n)
    have hl : (ArmKind.star n).large=1 := by cases n <;> simp [ArmKind.large] at *
    rw [hl]
    change CoeffNN (differentialE ((n : ℚ)+1) (geom 1^n+X)-X -
      (X-C (1/3)*X^2+C 2*X*C 1)*geom 1^n)
    convert H.add hdiff using 1
    simp only [map_one,map_ofNat]
    ring

private theorem smoothNN_ordinary_arm_weight : SmoothNN (X-C (1/3)*X^2) := by
  rw [show (X-C (1/3)*X^2 : ℚ⟦X⟧) = X*(1-C (1/3)*X) by ring]
  exact coeffNN_X.mul_smooth (smoothNN_one_sub_CX (by norm_num [rho]))

variable {ι : Type*} [DecidableEq ι]

/-- Aggregate star lower bound used in the one-direct-leaf case.
The extra 2t term is forced by the presence of at least one large arm. -/
theorem one_direct_star_sum (s : Finset ι) (n : ι → ℕ) (hlarge : ∃ i ∈ s, 0 < n i) :
    let R := fun i => (ArmKind.star (n i)).R
    let P := fun i => (ArmKind.star (n i)).P
    let h := ∑ i ∈ s, ((n i : ℚ)+1)
    SmoothNN (differentialE h (∏ i ∈ s,P i) -
      ((∏ i ∈ s,P i)-(∏ i ∈ s,R i)) -
      (C ((s.card : ℚ)+2)*X-C (s.card : ℚ)*C (1/3)*X^2)*(∏ i ∈ s,R i)) := by
  let R := fun i => (ArmKind.star (n i)).R
  let P := fun i => (ArmKind.star (n i)).P
  let U := fun i => (ArmKind.star (n i)).U
  let G := fun i => (ArmKind.star (n i)).large
  let A := ∏ i ∈ s,P i
  let B := ∏ i ∈ s,R i
  let W : ℚ⟦X⟧ := X-C (1/3)*X^2
  have hp (i : ι) : CoeffNN (P i) := (ArmKind.star (n i)).coeffNN_P
  have hr (i : ι) : CoeffNN (R i) := (ArmKind.star (n i)).coeffNN_R
  have hg (i : ι) : 0 ≤ G i := by
    dsimp [G]
    cases n i <;> simp [ArmKind.large]
  obtain ⟨j,hjs,hj⟩ := hlarge
  have hgj : G j = 1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    simp [G,hk,ArmKind.large]
  have hG : 1 ≤ ∑ i ∈ s,G i := by
    rw [← hgj]
    exact Finset.single_le_sum (fun i _ => hg i) hjs
  have HB : CoeffNN B := coeffNN_prod s R (fun i _ => hr i)
  have HI (i : ι) (hi : i ∈ s) :
      SmoothNN (U i*(∏ k ∈ s.erase i,P k) -
        (W+C 2*X*C (G i))*B) := by
    let Ai := ∏ k ∈ s.erase i,P k
    let Bi := ∏ k ∈ s.erase i,R k
    let f := W+C 2*X*C (G i)
    have Hb : R i*Bi=B := Finset.mul_prod_erase s R hi
    have Hdiff : CoeffNN (Ai-Bi) :=
      coeffNN_prod_difference _ _ _ (fun j _ => hr j)
        (fun j _ => by change CoeffNN (R j+X-R j); rw [add_sub_cancel_left]; exact coeffNN_X)
    have HF : SmoothNN f := smoothNN_ordinary_arm_weight.add
      ((((coeffNN_C (by norm_num)).mul coeffNN_X).mul (coeffNN_C (hg i))).smooth)
    have HU := (coeffNN_star_extra (n i)).mul (coeffNN_prod (s.erase i) P (fun j _ => hp j))
    have Hf := (HF.mul_coeffNN (hr i)).mul_coeffNN Hdiff
    change SmoothNN (U i*Ai-f*B)
    rw [← Hb]
    convert HU.smooth.add Hf using 1
    change U i * Ai - f * (R i * Bi) = (U i-f*R i)*Ai+f*R i*(Ai-Bi)
    ring
  have H := smoothNN_sum_differences s (fun i => U i*(∏ k ∈ s.erase i,P k))
    (fun i => (W+C 2*X*C (G i))*B) HI
  have HS : (∑ i ∈ s,(W+C 2*X*C (G i))*B) =
      (C (s.card : ℚ)*W+C 2*X*C (∑ i ∈ s,G i))*B := by
    rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.mul_sum,← map_sum]
    simp
  rw [HS] at H
  have Hr : CoeffNN (((C (s.card : ℚ)*W+C 2*X*C (∑ i ∈ s,G i))*B) -
      (C ((s.card : ℚ)+2)*X-C (s.card : ℚ)*C (1/3)*X^2)*B) := by
    have he : (C (s.card : ℚ)*W+C 2*X*C (∑ i ∈ s,G i))*B -
         (C ((s.card : ℚ)+2)*X-C (s.card : ℚ)*C (1/3)*X^2)*B =
          (C 2*X*C ((∑ i ∈ s,G i)-1))*B := by
      unfold W
      simp only [map_add,map_sub,map_one]
      ring
    rw [he]
    exact ((((coeffNN_C (by norm_num)).mul coeffNN_X).mul
      (coeffNN_C (sub_nonneg.mpr hG))).mul HB)
  have hU : (∑ i ∈ s, U i*(∏ k ∈ s.erase i,P k)) =
      differentialE (∑ i ∈ s,((n i : ℚ)+1)) A-X*armSum s P := by
    rw [show differentialE (∑ i ∈ s,((n i : ℚ)+1)) A =
      ∑ i ∈ s, differentialE ((n i : ℚ)+1) (P i)*∏ k ∈ s.erase i,P k
        from differentialE_finset_prod s _ _]
    rw [armSum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change (differentialE ((n i : ℚ)+1) (P i)-X)*_ = _
    ring
  rw [hU] at H
  have hcomp := armSum_upper s R (fun i _ => hr i)
  change CoeffNN (X*armSum s P-(A-B)) at hcomp
  change SmoothNN (differentialE (∑ i ∈ s, ((n i : ℚ)+1)) A-(A-B)-
    (C ((s.card : ℚ)+2)*X-C (s.card : ℚ)*C (1/3)*X^2)*B)
  convert (H.add Hr.smooth).add hcomp.smooth using 1
  ring

#print axioms one_direct_star_sum

end HTTrees.ForestAnalytic
