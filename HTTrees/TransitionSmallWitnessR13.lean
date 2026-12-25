module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness13 : Array (Array Nat) := #[#[0, 0, 92, 121, 51, 86], #[0, 0, 115, 151, 105, 141], #[0, 0, 122, 159, 120, 156], #[0, 0, 124, 161, 124, 160], #[0, 0, 125, 162, 125, 162], #[0, 0, 126, 162, 126, 162], #[0, 0, 126, 162, 126, 162], #[0, 0, 126, 162, 126, 162], #[0, 0, 126, 162, 126, 162], #[0, 0, 126, 162, 126, 162], #[0, 0, 126, 162, 126, 162], #[0, 0, 126, 162, 126, 162], #[124, 161, 126, 162, 126, 162]]
theorem transitionSmallCheck13 : transitionSmallRankCheck 13 transitionSmallWitness13 = true := by
  decide +kernel
#print axioms transitionSmallCheck13

end HTTrees.ForestAnalytic
