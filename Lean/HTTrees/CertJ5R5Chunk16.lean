module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11100010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010000W : Witness := #[(0,924870048),(2,412543600972),(5,293265764490),(7,293265764490)]
def n11100010000T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010000W
theorem n11100010000V : n11100010000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n11100010000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n11100010000B) n11100010000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n11100010000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[10250662145980992000,1405346066184720044160,-5326988391820936000000,0,8978917911390330000000,17957835822780660000000,-26936753734170990000000,8978917911390330000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3424),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000100W : Witness := #[(4,97948129492),(5,163259901865),(7,322454547627),(8,159194645762),(9,257142775254)]
def n1110001000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001000100W
theorem n1110001000100V : n1110001000100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1110001000100B) n1110001000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1110001000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[4909585886567280000,3634098476310625025000,-14871119300096564000000,0,47237642099710308000000,-16494980310685462000000,-39740491273913833000000,36615951604232423000000,-9872590884695859000000,0,0,0,0,0,0,4093928981974893360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001000100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001000100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3424,3456),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000101W : Witness := #[(0,188220446861),(4,228680521294),(5,177209255275),(7,177209255275),(9,228680521294)]
def n1110001000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001000101W
theorem n1110001000101V : n1110001000101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1110001000101B) n1110001000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,30617000000,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1110001000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[9886800887018754000,2494828239670410875000,-10851231537509350000000,1575895751703723000000,34129590364231773000000,-14700951554560302000000,-29581941833537315000000,28006046081833592000000,-7001511520458398000000,0,0,0,0,0,0,3640785990638366960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001000101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110001000100T n1110001000101T
theorem n111000100010V : n111000100010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n111000100010B := by
  change _ ∧ n1110001000100T.valid _ _ (n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001000101T.valid _ _ (n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110001000100B := by funext i; fin_cases i <;> rfl
  have R : n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000100V,n1110001000101V⟩

def n111000100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2112,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100011W : Witness := #[(0,256474093209),(4,296659691694),(5,75103261701),(7,75103261701),(9,296659691694)]
def n111000100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000100011W
theorem n111000100011V : n111000100011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n111000100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n111000100011B) n111000100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,459255000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n111000100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[149172360423845946000,8601620050187206485000,-59095851810570222000000,133943010145428453000000,-115662434110835187000000,45299232429573120000000,-6783393217095681000000,0,0,0,0,0,0,0,0,4723071485909502960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000100011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000100010T n111000100011T
theorem n11100010001V : n11100010001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n11100010001B := by
  change _ ∧ n111000100010T.valid _ _ (n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000100011T.valid _ _ (n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000100010B := by funext i; fin_cases i <;> rfl
  have R : n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100010V,n111000100011V⟩

def n1110001000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010000T n11100010001T
theorem n1110001000V : n1110001000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001000B := by
  change _ ∧ n11100010000T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010001T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010000B := by funext i; fin_cases i <;> rfl
  have R : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010000V,n11100010001V⟩

def n1110001001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001W : Witness := #[(0,256474093209),(4,296659691694),(5,75103261701),(7,75103261701),(9,296659691694)]
def n1110001001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001001W
theorem n1110001001V : n1110001001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1110001001B) n1110001001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,459255000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1110001001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[149172360423845946000,8601620050187206485000,-59095851810570222000000,133943010145428453000000,-115662434110835187000000,45299232429573120000000,-6783393217095681000000,0,0,0,0,0,0,0,0,4723071485909502960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110001000T n1110001001T
theorem n111000100V : n111000100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n111000100B := by
  change _ ∧ n1110001000T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001001T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001000B := by funext i; fin_cases i <;> rfl
  have R : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000V,n1110001001V⟩

def n1110001010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010000W : Witness := #[(0,192384758637),(4,233163658617),(5,170643962064),(7,170643962064),(9,233163658617)]
def n1110001010000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001010000W
theorem n1110001010000V : n1110001010000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001010000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1110001010000B) n1110001010000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1110001010000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[15338221409306778000,2312514401276291040000,-10449212373026976000000,1914165549363201000000,35175968217807330000000,-21416315207630067000000,-18984259196690751000000,20898424746053952000000,-5224606186513488000000,0,0,0,0,0,0,3712161302655878280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001010000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001W : Witness := #[(0,369745988099),(4,315127005951),(9,315127005951)]
def n1110001010001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001010001W
theorem n1110001010001V : n1110001010001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001010001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1110001010001B) n1110001010001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,214319000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1110001010001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1236937168830922886000,-5212406161278850000000,0,19296487082403534000000,-28944730623605301000000,67537704788412369000000,-86834191870815903000000,48241217706008835000000,-9648243541201767000000,0,0,0,0,0,0,5017086641424918840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001010001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110001010000T n1110001010001T
theorem n111000101000V : n111000101000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n111000101000B := by
  change _ ∧ n1110001010000T.valid _ _ (n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001010001T.valid _ _ (n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110001010000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010000V,n1110001010001V⟩

def n111000101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(2112,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101001W : Witness := #[(0,325428545308),(4,337285727346),(9,337285727346)]
def n111000101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101001W
theorem n111000101001V : n111000101001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n111000101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n111000101001B) n111000101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,489872000000,-551106000000,367404000000,-153085000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n111000101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[544568685062893672000,6900640595604964000000,-61960062684914892000000,165226833826439712000000,-185880188054744676000000,123920125369829784000000,-51633385570762410000000,10326677114152482000000,0,0,0,0,0,0,0,5369872099359290640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000101000T n111000101001T
theorem n11100010100V : n11100010100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n11100010100B := by
  change _ ∧ n111000101000T.valid _ _ (n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101001T.valid _ _ (n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000101000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000V,n111000101001V⟩

def n11100010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101W : Witness := #[(0,372506166490),(4,313746916755),(9,313746916755)]
def n11100010101T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010101W
theorem n11100010101V : n11100010101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n11100010101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n11100010101B) n11100010101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n11100010101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1280059253666281660000,-5323664811962165000000,0,19211978700575670000000,-19211978700575670000000,28817968050863505000000,-28817968050863505000000,9605989350287835000000,0,0,0,0,0,0,0,4995114462149674200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010100T n11100010101T
theorem n1110001010V : n1110001010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001010B := by
  change _ ∧ n11100010100T.valid _ _ (n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010101T.valid _ _ (n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100V,n11100010101V⟩

def n1110001011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011W : Witness := #[(0,319309822380),(4,340345088810),(9,340345088810)]
def n1110001011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001011W
theorem n1110001011V : n1110001011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1110001011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1110001011B) n1110001011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-153085000000,336787000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1110001011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[448976280594462920000,7240945608691540000000,-52101727920478850000000,114623801425053470000000,-83362764672766160000000,20840691168191540000000,0,0,0,0,0,0,0,0,0,5418579703729800400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110001010T n1110001011T
theorem n111000101V : n111000101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n111000101B := by
  change _ ∧ n1110001010T.valid _ _ (n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001011T.valid _ _ (n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001010B := by funext i; fin_cases i <;> rfl
  have R : n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010V,n1110001011V⟩

def n11100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000100T n111000101T
theorem n11100010V : n11100010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n11100010B := by
  change _ ∧ n111000100T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100V,n111000101V⟩

end HTTrees.Section8.CertJ5R5
