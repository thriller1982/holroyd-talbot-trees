module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness18 : Array (Array Nat) := #[#[0, 0, 88, 123, 48, 89], #[0, 0, 111, 153, 101, 143], #[0, 0, 117, 160, 114, 158], #[0, 0, 118, 162, 118, 162], #[0, 0, 119, 163, 119, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[0, 0, 120, 163, 120, 163], #[118, 163, 120, 163, 120, 163]]
theorem transitionSmallCheck18 : transitionSmallRankCheck 18 transitionSmallWitness18 = true := by
  decide +kernel
#print axioms transitionSmallCheck18

end HTTrees.ForestAnalytic
