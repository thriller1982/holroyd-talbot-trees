module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101010W : Witness := #[(0,1008995824),(2,402283836451),(5,298353583863),(7,298353583863)]
def n101101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101010W
theorem n101101010V : n101101010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101010B) n101101010W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[11183057901913696000,1177629312013362799780,-5952659133646675000000,9134691677133471000000,-9134691677133471000000,18269383354266942000000,-9134691677133471000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ5R1
