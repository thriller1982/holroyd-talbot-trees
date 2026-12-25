module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011010010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010010W : Witness := #[(1,198721877727),(2,259410936762),(3,180622395171),(7,180622395171),(8,180622395171)]
def n1011010010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010010W
theorem n1011010010V : n1011010010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011010010B) n1011010010W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[19322597014430088060,3005322896622089580360,-14178078840959874000000,11060231745901014000000,22120463491802028000000,-22120463491802028000000,5530115872950507000000,0,0,0,0,0,0,0,0,2068651028324970060000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010010W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
