module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110010W : Witness := #[(1,193881949721),(2,260249186248),(3,181956288010),(7,181956288010),(8,181956288010)]
def n10110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110010W
theorem n10110010V : n10110010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110010B) n10110010W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[94328748555651255380,2847189649264131497440,-14315773344653664000000,16712867010006510000000,5570955670002170000000,-5570955670002170000000,0,0,0,0,0,0,0,0,0,2018268442566671380000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
