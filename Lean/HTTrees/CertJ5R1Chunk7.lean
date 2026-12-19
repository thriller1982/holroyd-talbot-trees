module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101000W : Witness := #[(2,402291201099),(3,887658818),(5,297522911224),(7,298410570042),(8,887658818)]
def n101101000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101000W
theorem n101101000V : n101101000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101000B) n101101000W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[11686303513203580000,1191775905007831384220,-6037455491995863000000,9299501123160150000000,-9245146223098738000000,18300050295982534000000,-9136436422975914000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
