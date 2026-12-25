module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111000101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(2112,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101011W : Witness := #[(0,329857888236),(4,335071055882),(9,335071055882)]
def n111000101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101011W
theorem n111000101011V : n111000101011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101011B) n111000101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,520489000000,-673574000000,551106000000,-275553000000,61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[521438182628951678000,6654293829978388000000,-61553223107635164000000,174400798804966298000000,-225695151394662268000000,184659669322905492000000,-92329834661452746000000,20517741035878388000000,0,0,0,0,0,0,0,5334612669328380880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ5R6
