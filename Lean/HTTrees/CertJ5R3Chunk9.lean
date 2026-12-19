module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1024,1152)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101000W : Witness := #[(1,254161122914),(2,70883638885),(3,224985079400),(6,224985079400),(8,224985079400)]
def n1011101000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101000W
theorem n1011101000V : n1011101000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011101000B) n1011101000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011101000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[83130813669417754920,947453853997290835300,-4718123804247755000000,6888368175989800000000,-6888368175989800000000,13776736351979600000000,-6888368175989800000000,0,0,0,0,0,0,0,0,2645761374087698920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n101110100100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1152,1216)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110100100W : Witness := #[(1,254276044526),(2,78398630363),(3,222441775037),(6,222441775037),(8,222441775037)]
def n101110100100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110100100W
theorem n101110100100V : n101110100100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110100100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101110100100B) n101110100100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,244936000000,-244936000000,122468000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101110100100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[46726053283322618280,929522542919410172140,-4410168960483858000000,6810499826307829000000,-13620999652615658000000,34052499131539145000000,-27241999305231316000000,6810499826307829000000,0,0,0,0,0,0,0,2646957682785864280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110100100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110100100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110100101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1216,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110100101W : Witness := #[(1,28423366638),(6,323858877787),(8,323858877787),(9,323858877787)]
def n101110100101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110100101W
theorem n101110100101V : n101110100101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110100101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101110100101B) n101110100101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,61234000000,-183702000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101110100101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1481758769577149271640,-1478966072746916730000,-19831174522409158000000,29746761783613737000000,39662349044818316000000,-69409110828432053000000,39662349044818316000000,-9915587261204579000000,0,0,0,0,0,0,0,5451986369387300720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110100101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110100101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111010010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111010010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110100100T n101110100101T
theorem n10111010010V : n10111010010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111010010B := by
  change _ ∧ n101110100100T.valid _ _ (n10111010010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110100101T.valid _ _ (n10111010010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111010010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110100100B := by funext i; fin_cases i <;> rfl
  have R : n10111010010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110100100V,n101110100101V⟩

def n10111010011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111010011W : Witness := #[(1,29105882391),(6,323631372536),(8,323631372536),(9,323631372536)]
def n10111010011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111010011W
theorem n10111010011V : n10111010011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111010011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111010011B) n10111010011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-367404000000,306170000000,-153085000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111010011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1472380102514992347980,-1456419212622664440000,-29725865198804136000000,89177595596412408000000,-99086217329347120000000,89177595596412408000000,-49543108664673560000000,9908621732934712000000,0,0,0,0,0,0,0,5455469133522234220000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111010011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111010011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111010010T n10111010011T
theorem n1011101001V : n1011101001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101001B := by
  change _ ∧ n10111010010T.valid _ _ (n1011101001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111010011T.valid _ _ (n1011101001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111010010B := by funext i; fin_cases i <;> rfl
  have R : n1011101001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111010010V,n10111010011V⟩

def n101110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101000T n1011101001T
theorem n101110100V : n101110100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110100B := by
  change _ ∧ n1011101000T.valid _ _ (n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101001T.valid _ _ (n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101000B := by funext i; fin_cases i <;> rfl
  have R : n101110100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101000V,n1011101001V⟩

def n1011101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1024,1152)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101010W : Witness := #[(1,254161122914),(2,70883638885),(3,224985079400),(6,224985079400),(8,224985079400)]
def n1011101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101010W
theorem n1011101010V : n1011101010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011101010B) n1011101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[83130813669417754920,947453853997290835300,-4718123804247755000000,6888368175989800000000,-6888368175989800000000,13776736351979600000000,-6888368175989800000000,0,0,0,0,0,0,0,0,2645761374087698920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n1011101011W : Witness := #[(1,3304353019),(6,332231882327),(8,332231882327),(9,332231882327)]
def n1011101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101011W
theorem n1011101011V : n1011101011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011101011B) n1011101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-336787000000,214319000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1826927162582232601820,-2308770929322046330000,-30515830623617277000000,91547491870851831000000,-91547491870851831000000,61031661247234554000000,-20343887082411518000000,0,0,0,0,0,0,0,0,5323808229397120500000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n101110101V : n101110101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110101B := by
  change _ ∧ n1011101010T.valid _ _ (n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101011T.valid _ _ (n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101010B := by funext i; fin_cases i <;> rfl
  have R : n101110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101010V,n1011101011V⟩

def n10111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110100T n101110101T
theorem n10111010V : n10111010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111010B := by
  change _ ∧ n101110100T.valid _ _ (n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110101T.valid _ _ (n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110100B := by funext i; fin_cases i <;> rfl
  have R : n10111010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110100V,n101110101V⟩

def n1011101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101100W : Witness := #[(4,43730778917),(6,304179480722),(8,304179480722),(9,347910259639)]
def n1011101100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101100W
theorem n1011101100V : n1011101100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011101100B) n1011101100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011101100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1338315509665440060000,-1358820387718225380000,-19965031580632737000000,33294810516203578000000,25261378967592844000000,-37252252645061896000000,9313063161265474000000,0,0,0,0,0,0,0,0,5539023578070976760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101101W : Witness := #[(4,57937511388),(6,294708325741),(8,294708325741),(9,352645837129)]
def n1011101101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101101W
theorem n1011101101V : n1011101101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011101101B) n1011101101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011101101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1164830185517050840000,-1014749522943204390000,-18046169618424394000000,27069254427636591000000,34164745572302175000000,-43187830381514372000000,10796957595378593000000,0,0,0,0,0,0,0,0,5614417949596868360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101100T n1011101101T
theorem n101110110V : n101110110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110110B := by
  change _ ∧ n1011101100T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101101T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101100B := by funext i; fin_cases i <;> rfl
  have R : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101100V,n1011101101V⟩

def n1011101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101110W : Witness := #[(4,32937348098),(6,311375101268),(8,311375101268),(9,344312449366)]
def n1011101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101110W
theorem n1011101110V : n1011101110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011101110B) n1011101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1470119346199247640000,-1620224977643271720000,-20075185737761178000000,43175699835671754000000,-5042213933582330000000,-6508043115372958000000,-1008442786716466000000,0,0,0,0,0,0,0,0,5481743416364187440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101111W : Witness := #[(4,57719549851),(6,294853633432),(8,294853633432),(9,352573183284)]
def n1011101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101111W
theorem n1011101111V : n1011101111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011101111B) n1011101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1167491819923717180000,-1020028302871391280000,-18055067389575088000000,37877334236968860000000,1767199457818684000000,-10794733152606228000000,0,0,0,0,0,0,0,0,0,5613261239355238560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101111W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101110T n1011101111T
theorem n101110111V : n101110111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110111B := by
  change _ ∧ n1011101110T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101111T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101110B := by funext i; fin_cases i <;> rfl
  have R : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101110V,n1011101111V⟩

def n10111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110110T n101110111T
theorem n10111011V : n10111011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111011B := by
  change _ ∧ n101110110T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110111T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110110B := by funext i; fin_cases i <;> rfl
  have R : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110V,n101110111V⟩

def n1011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111010T n10111011T
theorem n1011101V : n1011101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011101B := by
  change _ ∧ n10111010T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111010B := by funext i; fin_cases i <;> rfl
  have R : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111010V,n10111011V⟩

end HTTrees.Section8.CertJ5R3
