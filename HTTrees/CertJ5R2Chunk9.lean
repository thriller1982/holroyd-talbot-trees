module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110000W : Witness := #[(1,198721877727),(2,259410936762),(3,180622395171),(7,180622395171),(8,180622395171)]
def n101110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110000W
theorem n101110000V : n101110000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101110000B) n101110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[74623755743935158060,3005322896622089580360,-14178078840959874000000,11060231745901014000000,22120463491802028000000,-22120463491802028000000,5530115872950507000000,0,0,0,0,0,0,0,0,2068651028324970060000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110000W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1024,1152)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100010W : Witness := #[(1,250789901042),(2,71204035798),(3,226002021053),(6,226002021053),(8,226002021053)]
def n1011100010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011100010W
theorem n1011100010V : n1011100010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011100010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011100010B) n1011100010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-91851000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011100010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[67959826992406798760,951736383715319446440,-4739449914552335000000,6919503878579701000000,-6919503878579701000000,13839007757159402000000,-6919503878579701000000,0,0,0,0,0,0,0,0,2610667696068990760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011100010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011100010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111000110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000110W : Witness := #[(1,202931907906),(2,254197544597),(3,180956849166),(7,180956849166),(8,180956849166)]
def n10111000110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111000110W
theorem n10111000110V : n10111000110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111000110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10111000110B) n10111000110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10111000110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[29160555868162624680,3196099070378373546660,-14378657180735339000000,5540355850915422000000,44322846807323376000000,-55403558509154220000000,27701779254577110000000,-5540355850915422000000,0,0,0,0,0,0,0,2112476516281720680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111000110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111000110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1152,1216)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001110W : Witness := #[(1,15287768021),(6,328237410660),(8,328237410660),(9,328237410660)]
def n101110001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110001110W
theorem n101110001110V : n101110001110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101110001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101110001110B) n101110001110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,244936000000,-275553000000,214319000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101110001110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1662259227701414329380,-1711906757528900000000,-30148934406531660000000,90446803219594980000000,-110546092823949420000000,120595737626126640000000,-80397158417417760000000,20099289604354440000000,0,0,0,0,0,0,0,5384957598921799780000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110001110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110001110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1216,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001111W : Witness := #[(1,31032593866),(6,322989135378),(8,322989135378),(9,322989135378)]
def n101110001111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110001111W
theorem n101110001111V : n101110001111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101110001111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101110001111B) n101110001111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101110001111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1445904544451815473480,-1194991266760896100000,-19777916715736452000000,29666875073604678000000,29666875073604678000000,-39555833431472904000000,9888958357868226000000,0,0,0,0,0,0,0,0,5465300821065887000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110001111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110001111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111000111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110001110T n101110001111T
theorem n10111000111V : n10111000111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111000111B := by
  change _ ∧ n101110001110T.valid _ _ (n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110001111T.valid _ _ (n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110001110B := by funext i; fin_cases i <;> rfl
  have R : n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110001110V,n101110001111V⟩

def n1011100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111000110T n10111000111T
theorem n1011100011V : n1011100011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011100011B := by
  change _ ∧ n10111000110T.valid _ _ (n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111000111T.valid _ _ (n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111000110B := by funext i; fin_cases i <;> rfl
  have R : n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111000110V,n10111000111V⟩

def n101110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100010T n1011100011T
theorem n101110001V : n101110001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101110001B := by
  change _ ∧ n1011100010T.valid _ _ (n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100011T.valid _ _ (n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100010B := by funext i; fin_cases i <;> rfl
  have R : n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100010V,n1011100011V⟩

def n10111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110000T n101110001T
theorem n10111000V : n10111000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111000B := by
  change _ ∧ n101110000T.valid _ _ (n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110001T.valid _ _ (n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110000B := by funext i; fin_cases i <;> rfl
  have R : n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110000V,n101110001V⟩

end HTTrees.Section8.CertJ5R2
