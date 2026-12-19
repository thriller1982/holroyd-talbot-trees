module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011011101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3360),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101000W : Witness := #[(4,105706891259),(5,142667423743),(7,310417880408),(8,167750456665),(9,273457347924)]
def n1011011101000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101000W
theorem n1011011101000V : n1011011101000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011101000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011011101000B) n1011011101000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011011101000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[14888815141010590000,8314377248601099390000,-53060650768854105000000,118902454082630115000000,-125574404252288168000000,83149438350948427000000,-10676345278307730000000,-23376177001642903000000,9504064244451736000000,0,0,0,0,0,0,4353670683122336160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3360,3392),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101001W : Witness := #[(4,120998238980),(5,79789843723),(7,279264455254),(8,199474611532),(9,320472850511)]
def n1011011101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101001W
theorem n1011011101001V : n1011011101001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011011101001B) n1011011101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,306170000000,-520489000000,428638000000,-183702000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011011101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[58932552380476800000,7897343956689005790000,-47637050559399656000000,81797795455033373000000,-15476871158040292000000,-58092401117467783000000,75072237130147400000000,-44213949576784760000000,9811917264095287000000,0,0,0,0,0,0,5102196977329549240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011101000T n1011011101001T
theorem n101101110100V : n101101110100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101110100B := by
  change _ ∧ n1011011101000T.valid _ _ (n101101110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101001T.valid _ _ (n101101110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011101000B := by funext i; fin_cases i <;> rfl
  have R : n101101110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011101000V,n1011011101001V⟩

def n10110111010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3360),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111010100W : Witness := #[(4,104112243307),(5,147189394072),(7,312988302486),(8,165798908414),(9,269911151721)]
def n10110111010100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111010100W
theorem n10110111010100V : n10110111010100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111010100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110111010100B) n10110111010100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110111010100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[17916799151560070000,8341171251836815560000,-57886986520138209000000,147920917418349483000000,-191559234476440034000000,158503755547472606000000,-61325540721014898000000,-1478302051503377000000,4506497678302424000000,0,0,0,0,0,0,4297212260765765640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111010100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111010100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3360),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111010101W : Witness := #[(0,49765918078),(2,290653757970),(4,62633198985),(5,267156962990),(7,267156962990),(9,62633198985)]
def n10110111010101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111010101W
theorem n10110111010101V : n10110111010101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111010101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110111010101B) n10110111010101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110111010101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[2092858830058462000,1884456601741716526600,-9377784017285915000000,9588203266618725000000,8688526858434680000000,-14441448818405915000000,22620993554270745000000,-20703352900947000000000,6261904082541085000000,0,0,0,0,0,0,997173139728347400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111010101W 30616999999938766000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3360),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111010100T n10110111010101T
theorem n1011011101010V : n1011011101010T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011101010B := by
  change _ ∧ n10110111010100T.valid _ _ (n1011011101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111010101T.valid _ _ (n1011011101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111010100B := by funext i; fin_cases i <;> rfl
  have R : n1011011101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111010100V,n10110111010101V⟩

def n1011011101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3360,3392),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101011W : Witness := #[(0,182903204742),(4,230501306286),(5,178047091343),(7,178047091343),(9,230501306286)]
def n1011011101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101011W
theorem n1011011101011V : n1011011101011T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011011101011B) n1011011101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,336787000000,-612340000000,520489000000,-214319000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011011101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[4995310856049528000,2629234179153279390000,-10902535591297262000000,-7057258494558462000000,83081111235791713000000,-130242634299871978000000,103619591020547961000000,-43949541666260603000000,7057258494558462000000,0,0,0,0,0,0,3669774417170400240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011101010T n1011011101011T
theorem n101101110101V : n101101110101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101110101B := by
  change _ ∧ n1011011101010T.valid _ _ (n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101011T.valid _ _ (n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011101010B := by funext i; fin_cases i <;> rfl
  have R : n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011101010V,n1011011101011V⟩

def n10110111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110100T n101101110101T
theorem n10110111010V : n10110111010T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111010B := by
  change _ ∧ n101101110100T.valid _ _ (n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110101T.valid _ _ (n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110100B := by funext i; fin_cases i <;> rfl
  have R : n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110100V,n101101110101V⟩

def n101101110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110110W : Witness := #[(4,113209434789),(7,257860376807),(8,257860376807),(9,371069811596)]
def n101101110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110110W
theorem n101101110110V : n101101110110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n101101110110B) n101101110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,153085000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n101101110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[455216497215369890000,7192446158165268000000,-55264378096899433000000,110528756193798866000000,-61618445242325125000000,7316711772255985000000,5969621903039333000000,-3466133264934813000000,0,0,0,0,0,0,0,5907743099250060640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3424),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101110W : Witness := #[(0,190909453870),(4,238485472226),(5,166059800839),(7,166059800839),(9,238485472226)]
def n1011011101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101110W
theorem n1011011101110V : n1011011101110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011011101110B) n1011011101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,183702000000,-306170000000,214319000000,-61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011011101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[23686396203904240000,2285623675397255470000,-10168505844575326000000,0,43810258218860652000000,-42511579497708442000000,5353691621415127000000,10817845205151431000000,-5084252922287663000000,0,0,0,0,0,0,3796889045634589840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3424,3456),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101111W : Witness := #[(0,196160469319),(4,243825099346),(5,158094665995),(7,158094665995),(9,243825099346)]
def n1011011101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101111W
theorem n1011011101111V : n1011011101111T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011011101111B) n1011011101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011011101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[35040763957151386000,2060082039734246350000,-9680768777537830000000,2624808677907567000000,31667115010521057000000,-19361537555075660000000,-17555194811260531000000,22395579200029446000000,-7465193066676482000000,0,0,0,0,0,0,3881900394671770640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011101110T n1011011101111T
theorem n101101110111V : n101101110111T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101110111B := by
  change _ ∧ n1011011101110T.valid _ _ (n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101111T.valid _ _ (n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011101110B := by funext i; fin_cases i <;> rfl
  have R : n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011101110V,n1011011101111V⟩

def n10110111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110110T n101101110111T
theorem n10110111011V : n10110111011T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111011B := by
  change _ ∧ n101101110110T.valid _ _ (n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110111T.valid _ _ (n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110110B := by funext i; fin_cases i <;> rfl
  have R : n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110110V,n101101110111V⟩

def n1011011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111010T n10110111011T
theorem n1011011101V : n1011011101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011101B := by
  change _ ∧ n10110111010T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111011T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111010B := by funext i; fin_cases i <;> rfl
  have R : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111010V,n10110111011V⟩

end HTTrees.Section8.CertJ5R4
