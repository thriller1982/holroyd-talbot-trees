module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n0B : GridBox (Fin System.j5.ncut) := fun i => (#[(0,2048),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n0W : Witness := #[(0,81821910178),(2,306059363274),(5,306059363274),(7,306059363274)]
def n0T : GridCover (Fin System.j5.ncut) Witness := .leaf n0W
theorem n0V : n0T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n0B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n0B) n0W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[906861195458977012000,-10068094280,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n0W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
