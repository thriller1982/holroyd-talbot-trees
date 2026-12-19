module

public import HTTrees.ForestArmWeights
public import HTTrees.ForestArmInteractions

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {ι : Type*} [DecidableEq ι]

theorem ArmKind.large_cases (k : ArmKind) : k.large=0 ∨ k.large=1 := by
  cases k with
  | path4 => exact Or.inl rfl
  | star n => cases n <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem ArmKind.small_R (k : ArmKind) (h : k.large=0) : k.R=1 ∨ k.R=1+X := by
  cases k with
  | path4 => exact Or.inr rfl
  | star n =>
    cases n with
    | zero => exact Or.inl (pow_zero _)
    | succ n => simp [ArmKind.large] at h

/-- All analytic estimates for the no-direct-leaf case with a mix of
stars and four-vertex arms, stated on the factorization produced by the graph. -/
theorem mixed_arm_differential (s : Finset ι) (k : ι → ArmKind) (h : ℚ)
    (hs : s.Nonempty) (P Q R : ℚ⟦X⟧) (n : ℚ)
    (hindex : (∑ i ∈ s, ((k i).rIndex+1))+n = h-1)
    (hP : P = (1-X)*Q+X*R) (hNNP : CoeffNN P) (hQ : CoeffNN Q) (hR : CoeffNN R) (hQR : CoeffNN (Q-R))
    (hEP : SmoothNN (differentialE n P)) (hEQ : SmoothNN (differentialE n Q)) :
    SmoothNN (differentialE h
      ((∏ i ∈ s,(k i).P)*P + X*(∏ i ∈ s,(k i).R)*Q)) := by
  let Pg := fun i => (k i).P
  let Rg := fun i => (k i).R
  let U := fun i => (k i).U
  let A := ∏ i ∈ s,Pg i
  let B := ∏ i ∈ s,Rg i
  let nA := ∑ i ∈ s,((k i).rIndex+1)
  let nB := ∑ i ∈ s,(k i).rIndex
  let small := s.filter (fun i => (k i).large=0)
  let g := s.card
  let d := (s \ small).card
  have hsmall : small ⊆ s := Finset.filter_subset _ _
  have hg : 1 ≤ g := Finset.card_pos.mpr hs
  have hd : d ≤ g := Finset.card_le_card Finset.sdiff_subset
  have hec : (small.card : ℚ) = (g : ℚ)-d := by
    have H := Finset.card_sdiff_add_card_eq_card hsmall
    have H' : (d : ℚ)+(small.card : ℚ)=(g : ℚ) := by exact_mod_cast H
    linarith
  have hsum : ∑ i ∈ s,(k i).large = (d : ℚ) := by
    have he : s \ small = s.filter (fun i => (k i).large=1) := by
      ext i
      rcases (k i).large_cases with h | h <;> simp [small,h]
    have H (i : ι) : (k i).large = if (k i).large=1 then 1 else 0 := by
      rcases (k i).large_cases with h | h <;> simp [h]
    conv_lhs => arg 2; ext i; rw [H]
    rw [← Finset.sum_filter, ← he]
    simp [d]
  have hBA : nB + (g : ℚ) = nA := by simp [nA,nB,g,Finset.sum_add_distrib]
  have hindexB : nB+n=h-(g : ℚ)-1 := by
    change nA+n=h-1 at hindex
    linarith
  have hA := coeffNN_prod s Pg (fun i _ => (k i).coeffNN_P)
  have hB := coeffNN_prod s Rg (fun i _ => (k i).coeffNN_R)
  have hE := parent_branch_comparison P Q R hP hQ hR hQR
  have hsumA := differentialE_finset_prod s (fun i => (k i).rIndex+1) Pg
  have hsumB := differentialE_finset_prod s (fun i => (k i).rIndex) Rg
  change SmoothNN (differentialE h (A*P+X*B*Q))
  apply no_direct_leaf_assemble nA nB n n h g d hg hd A B P Q R hindex hindexB hA hB hQ hR hP hQR hEP hEQ
  let aProd := fun i : ι => ∏ t ∈ s.erase i, Pg t
  let bProd := fun i : ι => ∏ t ∈ s.erase i, Rg t
  let Dterm := fun i : ι =>
    U i*bProd i*P + X*differentialE (k i).rIndex (Rg i)*bProd i*Q
  let base : ℚ⟦X⟧ := (X-C (1/3)*X^2)*B*P
  let bonus : ℚ⟦X⟧ := C (4-(1/3)*rho)*X^2*B*Q
  let interact := ∑ i ∈ s,U i*(aProd i-bProd i)*P
  let pairValue := C branchEta*X^2*B*Q
  have Hdirect (i : ι) (hi : i ∈ s) :
      SmoothNN (Dterm i-(base+C (k i).large*bonus)) := by
    have H := (arm_direct_term (k i) P Q hNNP hQ hE.1).mul_coeffNN
      (coeffNN_prod (s.erase i) Rg (fun j _ => (k j).coeffNN_R))
    have HB : Rg i*bProd i=B := Finset.mul_prod_erase s Rg hi
    have HH : Dterm i-(base+C (k i).large*bonus) =
        (U i*P+X*differentialE (k i).rIndex (Rg i)*Q-
          ((X-C (1/3)*X^2)*Rg i*P+C ((4-(1/3)*rho)*(k i).large)*X^2*Rg i*Q))*bProd i := by
      unfold Dterm base bonus
      rw [← HB,map_mul]
      ring
    rw [HH]
    exact H
  have HD := smoothNN_sum_differences s Dterm (fun i => base+C (k i).large*bonus) Hdirect
  have HDsum : (∑ i ∈ s, (base+C (k i).large*bonus)) = C (g : ℚ)*base + C (d : ℚ)*bonus := by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have HH : (∑ i ∈ s,C (k i).large) = C (d : ℚ) := by rw [← map_sum,hsum]
    rw [← Finset.sum_mul,HH]
    simp [g]
  rw [HDsum] at HD
  have hi := sum_branch_interactions s small hsmall Rg U P Q (fun i _ => (k i).coeffNN_R)
    hNNP (fun i _ => (k i).interaction_base) (fun i hi => (k i).small_R (Finset.mem_filter.mp hi).2) hE.2
  have HIcount :
      (∑ i ∈ s, ∑ _j ∈ small.erase i,pairValue) =
        C (((g : ℚ)-1)*((g : ℚ)-d))*pairValue := by
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Nat.cast_sum]
    rw [count_distinct_arm_pairs s small hsmall,Nat.cast_mul,Nat.cast_sub hg,← hec]
    simp [g,map_mul,map_sub,map_one]
  change SmoothNN (interact-∑ i ∈ s,∑ _j ∈ small.erase i,pairValue) at hi
  rw [HIcount] at hi
  have hu : SmoothNN ((X*armSum s Pg-(A-B))*P) :=
    ((armSum_upper s Rg (fun i _ => (k i).coeffNN_R)).mul hNNP).smooth
  have HF : (differentialE nA A-(A-B))*P+X*differentialE nB B*Q =
      (X*armSum s Pg-(A-B))*P+(∑ i ∈ s,Dterm i)+interact := by
    have H₀ : (∑ i ∈ s,Dterm i)+interact = ∑ i ∈ s,
        (U i*aProd i*P + X*differentialE (k i).rIndex (Rg i)*bProd i*Q) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Dterm]
      ring
    rw [add_assoc, H₀,Finset.sum_add_distrib]
    have H₁ : ∑ i ∈ s,U i*aProd i*P =
        (differentialE nA A-X*armSum s Pg)*P := by
      rw [← Finset.sum_mul]
      have hsum : ∑ i ∈ s, U i*aProd i =
          (∑ i ∈ s,differentialE ((k i).rIndex+1) (Pg i)*aProd i) -
          X*∑ i ∈ s,aProd i := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        unfold U ArmKind.U Pg
        ring
      rw [hsum]
      change _ = (differentialE nA A-X*armSum s Pg)*P
      change differentialE nA A = _ at hsumA
      rw [hsumA]
      rfl
    have H₂ : ∑ i ∈ s, X*differentialE (k i).rIndex (Rg i)*bProd i*Q =
        X*differentialE nB B*Q := by
      rw [← Finset.sum_mul]
      congr 1
      change differentialE nB B = _ at hsumB
      rw [hsumB,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    -- Replace the two symbolic derivatives by their finite sums before
    -- using the definitions of those sums inside the helper identities.
    change differentialE nA A = _ at hsumA
    change differentialE nB B = _ at hsumB
    rw [H₁,H₂]
    ring
  rw [HF]
  have HE : C (g : ℚ)*(X-C (1/3)*X^2)*B*P +
        C ((4-(1/3)*rho)*(d : ℚ)+branchEta*((g : ℚ)-1)*((g : ℚ)-d))*X^2*B*Q =
      C (g : ℚ)*base+C (d : ℚ)*bonus+C (((g : ℚ)-1)*((g : ℚ)-d))*pairValue := by
    dsimp [base,bonus,pairValue]
    simp only [map_add,map_mul]
    ring
  rw [HE]
  convert (hu.add HD).add hi using 1
  ring

#print axioms mixed_arm_differential

end HTTrees.ForestAnalytic
