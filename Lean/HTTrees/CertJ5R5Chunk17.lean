module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011W : Witness := #[(0,319309822380),(4,340345088810),(9,340345088810)]
def n11100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100011W
theorem n11100011V : n11100011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n11100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n11100011B) n11100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-153085000000,336787000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n11100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[448976280594462920000,7240945608691540000000,-52101727920478850000000,114623801425053470000000,-83362764672766160000000,20840691168191540000000,0,0,0,0,0,0,0,0,0,5418579703729800400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ5R5
