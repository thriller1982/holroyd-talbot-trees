module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111W : Witness := #[(0,351427836361),(4,324286081820),(9,324286081820)]
def n1011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011111W
theorem n1011111V : n1011111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011111B) n1011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1347900571909481194000,-4474028941947677000000,0,9928666967082940000000,9928666967082940000000,-9928666967082940000000,0,0,0,0,0,0,0,0,0,5162906822883128800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ5R1
