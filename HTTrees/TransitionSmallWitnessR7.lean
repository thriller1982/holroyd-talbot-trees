module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness7 : Array (Array Nat) := #[#[0, 0, 110, 125, 67, 81], #[0, 0, 137, 153, 127, 143], #[0, 0, 145, 161, 144, 160], #[0, 0, 149, 167, 150, 168], #[0, 0, 152, 170, 153, 172], #[0, 0, 153, 170, 154, 172], #[154, 173, 153, 170, 154, 172]]
theorem transitionSmallCheck7 : transitionSmallRankCheck 7 transitionSmallWitness7 = true := by
  decide +kernel
#print axioms transitionSmallCheck7

end HTTrees.ForestAnalytic
