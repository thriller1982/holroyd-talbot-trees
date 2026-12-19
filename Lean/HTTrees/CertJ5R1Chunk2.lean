module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n100B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100W : Witness := #[(0,7843307579),(2,375285049366),(5,308435821528),(7,308435821528)]
def n100T : GridCover (Fin System.j5.ncut) Witness := .leaf n100W
theorem n100V : n100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n100B) n100W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[86930154428939966000,1491021976115101543480,-7396656739006730000000,9443379547722776000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
