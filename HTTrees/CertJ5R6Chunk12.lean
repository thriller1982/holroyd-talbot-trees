module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3584),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111110W : Witness := #[(4,96253731319),(7,269164179121),(8,269164179121),(9,365417910440)]
def n10110111111110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111111110W
theorem n10110111111110V : n10110111111110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111111110B) n10110111111110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111111110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[611469162454300553000,7082895358058520000000,-74168997049328913000000,220159992459426728000000,-307863988361257132000000,266058988197285035000000,-117120992295393397000000,12934997049267679000000,2947000491793823000000,0,0,0,0,0,0,5817760085249569600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111111110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ5R6
