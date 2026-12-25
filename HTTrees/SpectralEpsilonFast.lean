module

public import HTTrees.SpectralEpsilonEnvelope

@[expose] public section

namespace HTTrees

open scoped BigOperators

theorem epsilonDir_closed (q e : ℚ) (i : ℕ) :
    epsilonDir q e i =
      (∏ j∈Finset.range (min (i-1) 5), (epsilonA q e (j+1))^2) *
        ((epsilonA q e 6)^2)^(i-6) := by
  by_cases h : i ≤ 6
  · rw [epsilonDir,min_eq_left (by omega),show i-6=0 by omega,pow_zero,mul_one]
  rw [epsilonDir,min_eq_right (by omega),show i-1=5+(i-6) by omega,Finset.prod_range_add]
  congr 1
  have E (j : ℕ) : epsilonA q e (5+j+1)=epsilonA q e 6 := by
    unfold epsilonA
    rw [min_eq_right (by omega),min_self]
  simp [E]

theorem epsilonRect_closed (q e f : ℚ) (i : ℕ) :
    epsilonRect q e f i =
      epsilonB q e f 0*epsilonB q e f 1*
        ((∏ j∈Finset.range (min (i-2) 4), epsilonA q e (j+2)*epsilonB q e f (j+2)) *
          (epsilonA q e 6*epsilonB q e f 6)^(i-6)) := by
  by_cases h : i ≤ 6
  · rw [epsilonRect,min_eq_left (by omega),show i-6=0 by omega,pow_zero,mul_one]
  rw [epsilonRect,min_eq_right (by omega),show i-2=4+(i-6) by omega,Finset.prod_range_add]
  congr 2
  have E (j : ℕ) : epsilonA q e (4+j+2)=epsilonA q e 6 := by
    unfold epsilonA
    rw [min_eq_right (by omega),min_self]
  have F (j : ℕ) : epsilonB q e f (4+j+2)=epsilonB q e f 6 := by
    unfold epsilonB
    rw [min_eq_right (by omega),min_self]
  simp [E,F]

#print axioms epsilonDir_closed
#print axioms epsilonRect_closed
end HTTrees
