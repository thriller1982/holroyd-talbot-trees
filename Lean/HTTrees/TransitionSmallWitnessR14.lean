module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness14 : Array (Array Nat) := #[#[0, 0, 91, 122, 50, 87], #[0, 0, 114, 151, 104, 142], #[0, 0, 120, 159, 118, 157], #[0, 0, 122, 161, 122, 160], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[0, 0, 124, 162, 124, 162], #[122, 161, 124, 162, 124, 162]]
theorem transitionSmallCheck14 : transitionSmallRankCheck 14 transitionSmallWitness14 = true := by
  decide +kernel
#print axioms transitionSmallCheck14

end HTTrees.ForestAnalytic
