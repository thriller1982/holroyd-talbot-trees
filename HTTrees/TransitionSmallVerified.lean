module

public import HTTrees.TransitionSmallWitnessR4
public import HTTrees.TransitionSmallWitnessR5
public import HTTrees.TransitionSmallWitnessR6
public import HTTrees.TransitionSmallWitnessR7
public import HTTrees.TransitionSmallWitnessR8
public import HTTrees.TransitionSmallWitnessR9
public import HTTrees.TransitionSmallWitnessR10
public import HTTrees.TransitionSmallWitnessR11
public import HTTrees.TransitionSmallWitnessR12
public import HTTrees.TransitionSmallWitnessR13
public import HTTrees.TransitionSmallWitnessR14
public import HTTrees.TransitionSmallWitnessR15
public import HTTrees.TransitionSmallWitnessR16
public import HTTrees.TransitionSmallWitnessR17
public import HTTrees.TransitionSmallWitnessR18
public import HTTrees.TransitionSmallWitnessR19
public import HTTrees.TransitionSmallWitnessR20
public import HTTrees.TransitionSmallWitnessR21

public import HTTrees.TransitionSmallConsequences

@[expose] public section

namespace HTTrees.ForestAnalytic

def transitionSmallWitness : ℕ → Array (Array Nat)
  | 4 => transitionSmallWitness4
  | 5 => transitionSmallWitness5
  | 6 => transitionSmallWitness6
  | 7 => transitionSmallWitness7
  | 8 => transitionSmallWitness8
  | 9 => transitionSmallWitness9
  | 10 => transitionSmallWitness10
  | 11 => transitionSmallWitness11
  | 12 => transitionSmallWitness12
  | 13 => transitionSmallWitness13
  | 14 => transitionSmallWitness14
  | 15 => transitionSmallWitness15
  | 16 => transitionSmallWitness16
  | 17 => transitionSmallWitness17
  | 18 => transitionSmallWitness18
  | 19 => transitionSmallWitness19
  | 20 => transitionSmallWitness20
  | 21 => transitionSmallWitness21
  | _ => #[]

theorem transitionSmall_rankCheck {r : ℕ} (h4 : 4≤r) (h21 : r≤21) :
    transitionSmallRankCheck r (transitionSmallWitness r)=true := by
  interval_cases r
  · exact transitionSmallCheck4
  · exact transitionSmallCheck5
  · exact transitionSmallCheck6
  · exact transitionSmallCheck7
  · exact transitionSmallCheck8
  · exact transitionSmallCheck9
  · exact transitionSmallCheck10
  · exact transitionSmallCheck11
  · exact transitionSmallCheck12
  · exact transitionSmallCheck13
  · exact transitionSmallCheck14
  · exact transitionSmallCheck15
  · exact transitionSmallCheck16
  · exact transitionSmallCheck17
  · exact transitionSmallCheck18
  · exact transitionSmallCheck19
  · exact transitionSmallCheck20
  · exact transitionSmallCheck21


#print axioms transitionSmall_rankCheck

end HTTrees.ForestAnalytic
