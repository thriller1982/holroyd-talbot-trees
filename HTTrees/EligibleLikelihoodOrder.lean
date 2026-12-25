module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees

variable {ι : Type*} [LinearOrder ι]

/-- A monotone likelihood ratio implies an order of normalized lower tails.
The statement allows zeros off the common support and avoids division. -/
theorem likelihoodRatio_lowerTail (R : Finset ι) (a b : ι → ℚ) (t : ι)
    (h : ∀ i∈R,∀ j∈R,i<j → b i*a j≤a i*b j) :
    (∑ i ∈ R.filter (fun i => i<t),b i)*(∑ j ∈ R,a j) ≤
      (∑ i ∈ R.filter (fun i => i<t),a i)*(∑ j ∈ R,b j) := by
  let L := R.filter (fun i => i<t)
  let H := R.filter (fun i => ¬i<t)
  have hc : (∑ i ∈ L,b i)*(∑ j ∈ H,a j) ≤ (∑ i ∈ L,a i)*(∑ j ∈ H,b j) := by
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hiR,hiL⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjR,hjH⟩ := Finset.mem_filter.mp hj
    exact h i hiR j hjR (hiL.trans_le (le_of_not_gt hjH))
  change (∑ i ∈ L,b i)*(∑ j ∈ R,a j) ≤ (∑ i ∈ L,a i)*(∑ j ∈ R,b j)
  rw [← Finset.sum_filter_add_sum_filter_not (p:=fun i => i<t) R a,
    ← Finset.sum_filter_add_sum_filter_not (p:=fun i => i<t) R b]
  change (∑ i ∈ L,b i)*((∑ i ∈ L,a i)+(∑ i ∈ H,a i)) ≤
    (∑ i ∈ L,a i)*((∑ i ∈ L,b i)+(∑ i ∈ H,b i))
  linarith

theorem likelihoodRatio_normalized_lowerTail (R : Finset ι) (a b : ι → ℚ) (t : ι)
    (ha : 0<∑ j ∈ R,a j) (hb : 0<∑ j ∈ R,b j)
    (h : ∀ i∈R,∀ j∈R,i<j → b i*a j≤a i*b j) :
    (∑ i ∈ R.filter (fun i => i<t),b i)/(∑ j ∈ R,b j) ≤
      (∑ i ∈ R.filter (fun i => i<t),a i)/(∑ j ∈ R,a j) := by
  rw [div_le_div_iff₀ hb ha]
  exact likelihoodRatio_lowerTail R a b t h

#print axioms likelihoodRatio_normalized_lowerTail

end HTTrees
