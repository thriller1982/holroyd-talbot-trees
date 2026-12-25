module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness17 : Array (Array Nat) := #[#[0, 0, 89, 123, 48, 89], #[0, 0, 111, 152, 101, 143], #[0, 0, 117, 160, 115, 158], #[0, 0, 119, 162, 119, 161], #[0, 0, 120, 162, 120, 162], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[0, 0, 121, 163, 121, 163], #[119, 162, 121, 163, 121, 163]]
theorem transitionSmallCheck17 : transitionSmallRankCheck 17 transitionSmallWitness17 = true := by
  decide +kernel
#print axioms transitionSmallCheck17

end HTTrees.ForestAnalytic
