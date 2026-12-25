module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness15 : Array (Array Nat) := #[#[0, 0, 90, 122, 49, 87], #[0, 0, 113, 152, 103, 142], #[0, 0, 119, 159, 117, 157], #[0, 0, 121, 161, 121, 161], #[0, 0, 122, 162, 122, 162], #[0, 0, 123, 162, 123, 162], #[0, 0, 123, 162, 123, 162], #[0, 0, 123, 162, 123, 162], #[0, 0, 123, 162, 123, 162], #[0, 0, 123, 163, 123, 162], #[0, 0, 123, 163, 123, 162], #[0, 0, 123, 163, 123, 162], #[0, 0, 123, 163, 123, 162], #[0, 0, 123, 163, 123, 162], #[121, 162, 123, 163, 123, 162]]
theorem transitionSmallCheck15 : transitionSmallRankCheck 15 transitionSmallWitness15 = true := by
  decide +kernel
#print axioms transitionSmallCheck15

end HTTrees.ForestAnalytic
