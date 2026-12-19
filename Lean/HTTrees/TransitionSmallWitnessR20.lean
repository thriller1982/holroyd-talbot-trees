module

public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness20 : Array (Array Nat) := #[#[0, 0, 87, 124, 47, 90], #[0, 0, 110, 153, 100, 144], #[0, 0, 115, 161, 113, 158], #[0, 0, 117, 163, 117, 162], #[0, 0, 118, 163, 118, 163], #[0, 0, 118, 163, 118, 163], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[0, 0, 119, 164, 119, 164], #[117, 163, 119, 164, 119, 164]]
theorem transitionSmallCheck20 : transitionSmallRankCheck 20 transitionSmallWitness20 = true := by
  decide +kernel
#print axioms transitionSmallCheck20

end HTTrees.ForestAnalytic
