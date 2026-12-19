module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1024,1152)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101000W : Witness := #[(1,249092835675),(2,71365322870),(3,226513947152),(6,226513947152),(8,226513947152)]
def n1011101000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101000W
theorem n1011101000V : n1011101000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011101000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011101000B) n1011101000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011101000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[25646899452397721500,953892199371255588600,-4750185429641994000000,6935177519952784000000,-6935177519952784000000,13870355039905568000000,-6935177519952784000000,0,0,0,0,0,0,0,0,2593001618952901500000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101001W : Witness := #[(4,19176980543),(6,320548679638),(8,320548679638),(9,339725660181)]
def n1011101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101001W
theorem n1011101001V : n1011101001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011101001B) n1011101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,244936000000,-244936000000,122468000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1649896723391263360000,-1659058225272059640000,-30617000000000000000000,83211044302093416000000,-63582566453140124000000,31791283226570062000000,-10401380537761677000000,0,0,0,0,0,0,0,0,5408717879636072040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101000T n1011101001T
theorem n101110100V : n101110100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110100B := by
  change _ ∧ n1011101000T.valid _ _ (n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101001T.valid _ _ (n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101000B := by funext i; fin_cases i <;> rfl
  have R : n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101000V,n1011101001V⟩

def n1011101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1024,1152)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101010W : Witness := #[(1,249092835675),(2,71365322870),(3,226513947152),(6,226513947152),(8,226513947152)]
def n1011101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101010W
theorem n1011101010V : n1011101010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011101010B) n1011101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[25646899452397721500,953892199371255588600,-4750185429641994000000,6935177519952784000000,-6935177519952784000000,13870355039905568000000,-6935177519952784000000,0,0,0,0,0,0,0,0,2593001618952901500000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101011W : Witness := #[(4,8318939962),(6,327787373359),(8,327787373359),(9,336106313321)]
def n1011101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101011W
theorem n1011101011V : n1011101011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011101011B) n1011101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-336787000000,214319000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1775840728604773240000,-1915378777410359520000,-30617000000030617000000,92615102954541513000000,-93124504924174621000000,61998102954510896000000,-20581133989898114000000,0,0,0,0,0,0,0,0,5351094837373509640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101010T n1011101011T
theorem n101110101V : n101110101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110101B := by
  change _ ∧ n1011101010T.valid _ _ (n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101011T.valid _ _ (n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101010B := by funext i; fin_cases i <;> rfl
  have R : n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101010V,n1011101011V⟩

def n10111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110100T n101110101T
theorem n10111010V : n10111010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111010B := by
  change _ ∧ n101110100T.valid _ _ (n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110101T.valid _ _ (n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110100B := by funext i; fin_cases i <;> rfl
  have R : n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110100V,n101110101V⟩

end HTTrees.Section8.CertJ5R1
