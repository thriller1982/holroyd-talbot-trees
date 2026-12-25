module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness21 : Array (Array Nat) := #[#[0, 0, 87, 125, 47, 90], #[0, 0, 109, 153, 99, 144], #[0, 0, 115, 161, 113, 159], #[0, 0, 116, 163, 116, 162], #[0, 0, 117, 163, 117, 163], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[0, 0, 118, 164, 118, 164], #[116, 163, 118, 164, 118, 164]]
theorem transitionSmallCheck21 : transitionSmallRankCheck 21 transitionSmallWitness21 = true := by
  decide +kernel
#print axioms transitionSmallCheck21

end HTTrees.ForestAnalytic
