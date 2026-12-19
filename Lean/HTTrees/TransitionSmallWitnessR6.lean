module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness6 : Array (Array Nat) := #[#[0, 0, 119, 130, 75, 81], #[0, 0, 148, 156, 138, 146], #[0, 0, 157, 165, 157, 166], #[0, 0, 163, 174, 165, 177], #[0, 0, 165, 174, 167, 177], #[170, 182, 165, 174, 167, 177]]
theorem transitionSmallCheck6 : transitionSmallRankCheck 6 transitionSmallWitness6 = true := by
  decide +kernel
#print axioms transitionSmallCheck6

end HTTrees.ForestAnalytic
