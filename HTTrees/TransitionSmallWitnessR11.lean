module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness11 : Array (Array Nat) := #[#[0, 0, 95, 121, 53, 84], #[0, 0, 119, 151, 109, 140], #[0, 0, 126, 158, 124, 156], #[0, 0, 128, 160, 128, 160], #[0, 0, 130, 162, 130, 162], #[0, 0, 130, 162, 130, 162], #[0, 0, 131, 162, 131, 162], #[0, 0, 131, 162, 131, 162], #[0, 0, 131, 162, 131, 162], #[0, 0, 131, 162, 131, 162], #[128, 162, 131, 162, 131, 162]]
theorem transitionSmallCheck11 : transitionSmallRankCheck 11 transitionSmallWitness11 = true := by
  decide +kernel
#print axioms transitionSmallCheck11

end HTTrees.ForestAnalytic
