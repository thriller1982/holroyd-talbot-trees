module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness9 : Array (Array Nat) := #[#[0, 0, 100, 121, 58, 82], #[0, 0, 125, 151, 115, 140], #[0, 0, 132, 158, 131, 157], #[0, 0, 135, 161, 135, 161], #[0, 0, 137, 163, 138, 163], #[0, 0, 138, 164, 138, 164], #[0, 0, 138, 164, 138, 164], #[0, 0, 138, 164, 138, 164], #[137, 163, 138, 164, 138, 164]]
theorem transitionSmallCheck9 : transitionSmallRankCheck 9 transitionSmallWitness9 = true := by
  decide +kernel
#print axioms transitionSmallCheck9

end HTTrees.ForestAnalytic
