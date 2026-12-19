module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010W : Witness := #[(1,250959093181),(2,50517780350),(3,232841042156),(6,232841042156),(8,232841042156)]
def n1010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1010W
theorem n1010V : n1010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1010B) n1010W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[86794481957823394180,1095748599423728543000,-5582191306714302000000,7128894187690252000000,0,0,0,0,0,0,0,0,0,0,0,2612428949013710180000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
