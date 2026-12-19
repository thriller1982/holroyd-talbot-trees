module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110010W : Witness := #[(4,121417892325),(7,252388071783),(8,252388071783),(9,373805964108)]
def n10110110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110010W
theorem n10110110010V : n10110110010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110110010B) n10110110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[463989392296245000000,7245481002305364000000,-50081645171995191000000,80698645171964574000000,-11737279578245697000000,-11152354827943575000000,-11737279578245697000000,7727365593780111000000,0,0,0,0,0,0,0,5951304945609210720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110011W : Witness := #[(4,144464337489),(7,237023775007),(8,237023775007),(9,381488112496)]
def n10110110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110011W
theorem n10110110011V : n10110110011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110110011B) n10110110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-61234000000,336787000000,-398021000000,183702000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[196670294693718280000,7394384084509968000000,-36284784596946595000000,12924741516366531000000,135737193862579671000000,-173611150781938373000000,77337086161129511000000,-11680021540290032000000,0,0,0,0,0,0,0,6073611200950816640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110110010T n10110110011T
theorem n1011011001V : n1011011001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011011001B := by
  change _ ∧ n10110110010T.valid _ _ (n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110011T.valid _ _ (n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110010B := by funext i; fin_cases i <;> rfl
  have R : n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110010V,n10110110011V⟩

end HTTrees.Section8.CertJ5R1
