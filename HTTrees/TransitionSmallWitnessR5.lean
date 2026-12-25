module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness5 : Array (Array Nat) := #[#[0, 0, 145, 144, 88, 83], #[0, 0, 169, 165, 161, 154], #[0, 0, 178, 173, 182, 179], #[0, 0, 185, 184, 189, 187], #[198, 197, 185, 184, 189, 187]]
theorem transitionSmallCheck5 : transitionSmallRankCheck 5 transitionSmallWitness5 = true := by
  decide +kernel
#print axioms transitionSmallCheck5

end HTTrees.ForestAnalytic
