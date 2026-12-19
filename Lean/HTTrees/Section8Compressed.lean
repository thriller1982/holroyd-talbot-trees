module

public import HTTrees.Section8Kernel

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation
open scoped BigOperators

/-- Extract the block of sixteen moment coefficients of a row
before multiplying by any atom. -/
def leafMoment (s : System) (rows : Array (Row s)) (w : Witness)
    (i : Fin w.size) (g : Fin s.groups) (j : Fin 16) : Int :=
  (rows[w[i].1]?.map fun r => r.get (s.nvar+g.val*16+j)).getD 0

def compressedMoments (s : System) (rows : Array (Row s)) (w : Witness)
    (g : Fin s.groups) (j : Fin 16) : Int :=
  ∑ i : Fin w.size, leafWeight w i * leafMoment s rows w i g j

theorem leaf_atom_reorder (s : System) (atoms : Array (Array Int))
    (rows : Array (Row s)) (w : Witness) (a : Fin s.groups × Fin atoms.size) :
    intWeighted (leafWeight w) (leafAtom s atoms rows w) a =
      ∑ j : Fin 16, compressedMoments s rows w a.1 j * atoms[a.2][j.val]?.getD 0 := by
  change (∑ i : Fin w.size, leafWeight w i *
    ∑ j : Fin 16, leafMoment s rows w i a.1 j * atoms[a.2][j.val]?.getD 0) = _
  simp only [Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [compressedMoments,Finset.sum_mul]
  simp only [mul_assoc]

/-- Supply precomputed combined columns with equality proofs, so certified
integer dot products never have to repeat the symbolic row combinations. -/
theorem leafVerified_of_compressed (s : System) (atoms : Array (Array Int))
    (rows : Array (Row s)) (w : Witness) (gain pen : Int)
    (v : Fin s.groups → Fin 16 → Int)
    (hw : ∀ i : Fin w.size, w[i].1 < rows.size ∧ 0 < leafWeight w i)
    (hgain : gain = leafGain w) (hpos : 0 < gain)
    (hpen : pen = intPenalty (intWeighted (leafWeight w) (leafOrdinary s rows w)))
    (hv : v = compressedMoments s rows w) (hD : ∀ a, 0 < leafDenom s atoms a)
    (hcheck : ∀ a : Fin s.groups × Fin atoms.size,
      (10000000*pen+gain) * leafDenom s atoms a ≤
        10000000 * ∑ j : Fin 16, v a.1 j * atoms[a.2][j.val]?.getD 0) :
    LeafVerified s atoms rows w := by
  refine ⟨hw,hgain ▸ hpos,hD,?_⟩
  intro a
  simpa only [leaf_atom_reorder,← hgain,← hpen,← hv] using hcheck a

#print axioms leafVerified_of_compressed

end HTTrees.Section8
