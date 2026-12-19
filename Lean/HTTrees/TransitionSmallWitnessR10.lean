module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness10 : Array (Array Nat) := #[#[0, 0, 97, 121, 55, 83], #[0, 0, 122, 151, 112, 140], #[0, 0, 128, 158, 127, 156], #[0, 0, 131, 160, 131, 160], #[0, 0, 133, 162, 133, 162], #[0, 0, 134, 163, 134, 163], #[0, 0, 134, 163, 134, 163], #[0, 0, 134, 163, 134, 163], #[0, 0, 134, 163, 134, 163], #[132, 162, 134, 163, 134, 163]]
theorem transitionSmallCheck10 : transitionSmallRankCheck 10 transitionSmallWitness10 = true := by
  decide +kernel
#print axioms transitionSmallCheck10

end HTTrees.ForestAnalytic
