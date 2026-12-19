module

public import HTTrees.Section8Compressed
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation
open scoped BigOperators

/-- An ordered list sum for kernel replay, extensionally equal to the
certificate's finite sum. -/
def compressedMomentsFast (s : System) (rows : Array (Row s)) (w : Witness)
    (g : Fin s.groups) (j : Fin 16) : Int :=
  (List.ofFn (fun i : Fin w.size => leafWeight w i * leafMoment s rows w i g j)).sum

theorem compressedMomentsFast_eq (s : System) (rows : Array (Row s)) (w : Witness)
    (g : Fin s.groups) (j : Fin 16) :
    compressedMomentsFast s rows w g j = compressedMoments s rows w g j := by
  simp only [compressedMomentsFast, compressedMoments, List.sum_ofFn]

#print axioms compressedMomentsFast_eq

end HTTrees.Section8
