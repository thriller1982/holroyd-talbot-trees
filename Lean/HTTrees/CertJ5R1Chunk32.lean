module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001W : Witness := #[(0,371729895709),(4,314135052146),(9,314135052146)]
def n111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111001W
theorem n111001V : n111001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n111001B) n111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1652646542146213906000,-5292374501176535000000,0,19235745783108164000000,-9617872891554082000000,0,0,0,0,0,0,0,0,0,0,5001293903608122640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ5R1
