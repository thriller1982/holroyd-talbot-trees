module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness16 : Array (Array Nat) := #[#[0, 0, 89, 122, 49, 88], #[0, 0, 112, 152, 102, 142], #[0, 0, 118, 160, 116, 157], #[0, 0, 120, 162, 120, 161], #[0, 0, 121, 162, 121, 162], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[0, 0, 122, 163, 122, 163], #[120, 162, 122, 163, 122, 163]]
theorem transitionSmallCheck16 : transitionSmallRankCheck 16 transitionSmallWitness16 = true := by
  decide +kernel
#print axioms transitionSmallCheck16

end HTTrees.ForestAnalytic
