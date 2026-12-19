module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n110B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110W : Witness := #[(0,27491308197),(2,358420545268),(5,307044073268),(7,307044073268)]
def n110T : GridCover (Fin System.j5.ncut) Witness := .leaf n110W
theorem n110V : n110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n110B) n110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-25000000000,80617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[304695900670452738000,1672763345879049113040,-7827774948022356000000,9400768391246356000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ5R6
