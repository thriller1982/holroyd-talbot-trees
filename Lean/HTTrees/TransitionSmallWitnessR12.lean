module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness12 : Array (Array Nat) := #[#[0, 0, 93, 121, 52, 85], #[0, 0, 117, 151, 107, 141], #[0, 0, 123, 158, 121, 156], #[0, 0, 126, 160, 126, 160], #[0, 0, 127, 162, 127, 162], #[0, 0, 128, 162, 128, 162], #[0, 0, 128, 162, 128, 162], #[0, 0, 128, 162, 128, 162], #[0, 0, 128, 162, 128, 162], #[0, 0, 128, 162, 128, 162], #[0, 0, 128, 162, 128, 162], #[126, 161, 128, 162, 128, 162]]
theorem transitionSmallCheck12 : transitionSmallRankCheck 12 transitionSmallWitness12 = true := by
  decide +kernel
#print axioms transitionSmallCheck12

end HTTrees.ForestAnalytic
