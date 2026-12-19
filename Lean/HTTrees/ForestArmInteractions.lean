module

public import HTTrees.ForestArmPair

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {ι : Type*} [DecidableEq ι]

theorem coeffNN_sum_subset {s t : Finset ι} (h : t ⊆ s) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, CoeffNN (f i)) : CoeffNN ((∑ i ∈ s, f i)-(∑ i ∈ t, f i)) := by
  have H := Finset.sum_sdiff h (f := f)
  rw [← H,add_sub_cancel_right]
  exact coeffNN_sum _ _ (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)

theorem smoothNN_sum_differences (s : Finset ι) (f g : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, SmoothNN (f i-g i)) :
    SmoothNN ((∑ i ∈ s,f i) - (∑ i ∈ s,g i)) := by
  rw [← Finset.sum_sub_distrib]
  exact smoothNN_sum s _ h

/-- Interaction estimate, summed over all i and the small arms j distinct
from i. The constant term on the right is counted separately below. -/
theorem sum_branch_interactions (s small : Finset ι) (hsmall : small ⊆ s)
    (R U : ι → ℚ⟦X⟧) (P Q : ℚ⟦X⟧)
    (hR : ∀ i ∈ s, CoeffNN (R i)) (hP : CoeffNN P)
    (hU : ∀ i ∈ s, SmoothNN (U i-C pairLambda*X*R i))
    (hSmallR : ∀ i ∈ small, R i=1 ∨ R i=1+X)
    (hPQ : SmoothNN (P-C (1-rho)*Q)) :
    SmoothNN ((∑ i ∈ s, U i * ((∏ k ∈ s.erase i, (R k+X)) - (∏ k ∈ s.erase i,R k)) * P)
      - ∑ i ∈ s, ∑ _j ∈ small.erase i, C branchEta*X^2*(∏ k ∈ s,R k)*Q) := by
  apply smoothNN_sum_differences
  intro i hi
  let A := s.erase i
  let T := small.erase i
  let f : ι → ℚ⟦X⟧ := fun j => ∏ k ∈ A.erase j, R k
  let l := ∑ j ∈ T, f j
  let M := (∏ k ∈ A, (R k+X))-(∏ k ∈ A,R k)
  let v := C branchEta*X^2*(∏ k ∈ s,R k)*Q
  change SmoothNN (U i*M*P - ∑ _j ∈ T,v)
  have htA : T ⊆ A := Finset.erase_subset_erase _ hsmall
  have hAs : A ⊆ s := Finset.erase_subset _ _
  have hf (j : ι) : CoeffNN (f j) :=
    coeffNN_prod _ _ (fun k hk => hR k (hAs (Finset.mem_of_mem_erase hk)))
  have hl : CoeffNN l := coeffNN_sum _ _ (fun j _ => hf j)
  have hb : CoeffNN (M-X*l) := by
    have H₁ := armSum_lower A R (fun j hj => hR j (hAs hj))
    have H₂ := coeffNN_X.mul (coeffNN_sum_subset htA f (fun j _ => hf j))
    convert H₁.add H₂ using 1
    change M-X*l = (M-X*armSum A R)+X*(armSum A R-l)
    ring
  have hUs : SmoothNN (U i) := by
    have HH := ((coeffNN_C pairLambda_nonnegative).mul coeffNN_X).mul (hR i hi)
    simpa only [sub_add_cancel] using (hU i hi).add HH.smooth
  have H₁ : SmoothNN (U i*M*P-U i*(X*l)*P) := by
    convert (hUs.mul_coeffNN hb).mul_coeffNN hP using 1
    ring
  have H₂ : SmoothNN (U i*(X*l)*P-∑ _j ∈ T,v) := by
    have he : U i*(X*l)*P = ∑ j ∈ T, U i*(X*f j)*P := by
      unfold l
      rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
    rw [he]
    apply smoothNN_sum_differences
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hjs := hsmall hj'.2
    have hjA : j ∈ A := Finset.mem_erase.mpr ⟨hj'.1,hjs⟩
    have hprod : R i*R j*f j = ∏ k ∈ s, R k := by
      rw [mul_assoc,show R j * f j = ∏ k ∈ A,R k from Finset.mul_prod_erase A R hjA]
      exact Finset.mul_prod_erase s R hi
    have H := one_branch_interaction (U i) (R i) (R j) (f j) P Q
      (hf j) (hR i hi) (hR j hjs) hP (hU i hi) (small_arm_smoothed_upper _ (hSmallR j hj'.2)) hPQ
    rwa [hprod] at H
  convert H₁.add H₂ using 1
  ring

/-- Ordered pairs with the second index in the small subfamily
and a distinct first index. -/
theorem count_distinct_arm_pairs (s small : Finset ι) (hs : small ⊆ s) :
    (∑ i ∈ s,(small.erase i).card) = (s.card-1)*small.card := by
  classical
  have H₁ (i : ι) : (small.erase i).card = ∑ j ∈ small, if j ≠ i then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
    ext x
    simp [and_comm]
  have H₂ (j : ι) : (∑ i ∈ s, if j ≠ i then 1 else 0) = (s.erase j).card := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    apply congrArg Finset.card
    ext x
    simp [ne_comm,and_comm]
  simp_rw [H₁]
  rw [Finset.sum_comm]
  simp_rw [H₂]
  rw [show (∑ j ∈ small, (s.erase j).card) = ∑ j ∈ small, (s.card-1) from
    Finset.sum_congr rfl fun j hj => Finset.card_erase_of_mem (hs hj)]
  simp [mul_comm]

#print axioms count_distinct_arm_pairs
#print axioms sum_branch_interactions

end HTTrees.ForestAnalytic
