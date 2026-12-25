module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness19 : Array (Array Nat) := #[#[0, 0, 88, 124, 48, 90], #[0, 0, 110, 153, 100, 143], #[0, 0, 116, 160, 114, 158], #[0, 0, 117, 162, 117, 162], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[0, 0, 119, 163, 119, 163], #[117, 163, 119, 163, 119, 163]]
theorem transitionSmallCheck19 : transitionSmallRankCheck 19 transitionSmallWitness19 = true := by
  decide +kernel
#print axioms transitionSmallCheck19

end HTTrees.ForestAnalytic
