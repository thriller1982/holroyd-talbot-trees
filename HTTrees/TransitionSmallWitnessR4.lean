module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness4 : Array (Array Nat) := #[#[0, 0, 188, 0, 106, 0], #[0, 0, 185, 0, 187, 0], #[0, 0, 198, 0, 206, 0], #[222, 0, 198, 0, 206, 0]]
theorem transitionSmallCheck4 : transitionSmallRankCheck 4 transitionSmallWitness4 = true := by
  decide +kernel

#print axioms transitionSmallCheck4

end HTTrees.ForestAnalytic
