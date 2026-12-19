module

public import HTTrees.Section8Replay
public import HTTrees.IntegerSeparation

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation
open scoped BigOperators

def leafOrdinary (s : System) (rows : Array (Row s)) (w : Witness)
    (i : Fin w.size) (j : Fin s.nvar) : Int :=
  ((rows[w[i].1]?.map fun r => r.get j).getD 0)

def leafAtom (s : System) (atoms : Array (Array Int)) (rows : Array (Row s)) (w : Witness)
    (i : Fin w.size) (a : Fin s.groups × Fin atoms.size) : Int :=
  ∑ j : Fin 16, (rows[w[i].1]?.map (fun r => r.get (s.nvar+a.1.val*16+j))).getD 0 *
    atoms[a.2][j.val]?.getD 0

def leafDenom (s : System) (atoms : Array (Array Int)) (a : Fin s.groups × Fin atoms.size) : Int :=
  atoms[a.2][0]?.getD 0

def leafWeight (w : Witness) (i : Fin w.size) : Int := w[i].2

def leafGain (w : Witness) : Int := scale * ∑ i : Fin w.size, leafWeight w i

/-- Kernel-checkable arithmetic certificate proposition. Its soundness does
not rely on the fast command-line replay or a native reduction axiom. -/
def LeafVerified (s : System) (atoms : Array (Array Int)) (rows : Array (Row s))
    (w : Witness) : Prop :=
  (∀ i : Fin w.size, w[i].1 < rows.size ∧ 0 < leafWeight w i) ∧
  0 < leafGain w ∧
  (∀ a, 0 < leafDenom s atoms a) ∧
  ∀ a,
    (10000000 * intPenalty (intWeighted (leafWeight w) (leafOrdinary s rows w)) + leafGain w) *
      leafDenom s atoms a ≤ 10000000 * intWeighted (leafWeight w) (leafAtom s atoms rows w) a

instance (s : System) (atoms : Array (Array Int)) (rows : Array (Row s)) (w : Witness) :
    Decidable (LeafVerified s atoms rows w) := by
  unfold LeafVerified
  infer_instance

/-- For a checked leaf, all assignments to the ordinary variables and atom masses
are excluded by the relaxed rows named in that leaf. -/
theorem leaf_verified_excludes (s : System) (atoms : Array (Array Int)) (rows : Array (Row s))
    (w : Witness) (hv : LeafVerified s atoms rows w)
    (x : Fin s.nvar → ℚ) (m : Fin s.groups × Fin atoms.size → ℚ)
    (hx : ∀ j, 0 ≤ x j) (hx' : ∀ j, x j ≤ 1) (hm : ∀ a, 0 ≤ m a) (hn : ∑ a, m a = 1)
    (hrow : ∀ i : Fin w.size,
      dot (fun j => (leafOrdinary s rows w i j : ℚ)) x +
        dot m (fun a => (leafAtom s atoms rows w i a : ℚ) / (leafDenom s atoms a : ℚ)) ≤ 0) : False := by
  exact infeasible_of_integer_check (leafOrdinary s rows w) (leafAtom s atoms rows w)
    (leafDenom s atoms) (leafWeight w) (leafGain w) 10000000 x m
    (fun i => (hv.1 i).2.le) hv.2.2.1 hv.2.1 (by decide)
    hx hx' hm hn hv.2.2.2 hrow

#print axioms leaf_verified_excludes

end HTTrees.Section8
