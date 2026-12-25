module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness8 : Array (Array Nat) := #[#[0, 0, 104, 123, 61, 82], #[0, 0, 130, 151, 120, 141], #[0, 0, 138, 160, 136, 158], #[0, 0, 141, 163, 141, 163], #[0, 0, 143, 166, 144, 166], #[0, 0, 144, 167, 144, 167], #[0, 0, 144, 167, 145, 167], #[144, 167, 144, 167, 145, 167]]
theorem transitionSmallCheck8 : transitionSmallRankCheck 8 transitionSmallWitness8 = true := by
  decide +kernel
#print axioms transitionSmallCheck8

end HTTrees.ForestAnalytic
