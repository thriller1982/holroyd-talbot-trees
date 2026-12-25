module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101111010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010000W : Witness := #[(4,112400250832),(7,258399832779),(8,258399832779),(9,370800083611)]
def n101111010000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111010000W
theorem n101111010000V : n101111010000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111010000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101111010000B) n101111010000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101111010000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[399959773058271784000,7187218020632013000000,-47468566081167858000000,74644207601475131000000,-4470069200471299000000,-27175641520307273000000,7911427680194643000000,0,0,0,0,0,0,0,0,5903448803157353240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111010000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010001W : Witness := #[(4,113482854509),(7,257678096994),(8,257678096994),(9,371160951503)]
def n101111010001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111010001W
theorem n101111010001V : n101111010001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111010001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101111010001B) n101111010001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101111010001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[385778336462847083000,7194212722982649000000,-55225312069657086000000,125288963547983576000000,-128763468104485629000000,119933816626159139000000,-77012660591330596000000,19253165147832649000000,0,0,0,0,0,0,0,5909194123127022520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111010001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101111010000T n101111010001T
theorem n10111101000V : n10111101000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111101000B := by
  change _ ∧ n101111010000T.valid _ _ (n10111101000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111010001T.valid _ _ (n10111101000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111101000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101111010000B := by funext i; fin_cases i <;> rfl
  have R : n10111101000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101111010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010000V,n101111010001V⟩

def n10111101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101001W : Witness := #[(4,128114889909),(7,247923406727),(8,247923406727),(9,376038296636)]
def n10111101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101001W
theorem n10111101001V : n10111101001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111101001B) n10111101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-122468000000,336787000000,-336787000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[194107749460267883000,7288750303695588000000,-41621532078219501000000,45035393212709060000000,65919442259064060000000,-111463467921627414000000,57565822640522060000000,-11513164528104412000000,0,0,0,0,0,0,0,5986845554614294240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111101000T n10111101001T
theorem n1011110100V : n1011110100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110100B := by
  change _ ∧ n10111101000T.valid _ _ (n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111101001T.valid _ _ (n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111101000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101000V,n10111101001V⟩

def n101111010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010100W : Witness := #[(4,100368259663),(7,266421160225),(8,266421160225),(9,366789419888)]
def n101111010100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111010100W
theorem n101111010100V : n101111010100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111010100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101111010100B) n101111010100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101111010100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[557571393526983281000,7109479325689104000000,-65256133300870600000000,169286283264380642000000,-201914349914815942000000,169286283264380642000000,-84643141632190321000000,16314033325217650000000,0,0,0,0,0,0,0,5839595667729665920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111010100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111010100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111101010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3616),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101010100W : Witness := #[(4,95306747935),(7,269795501377),(8,269795501377),(9,365102249312)]
def n10111101010100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101010100W
theorem n10111101010100V : n10111101010100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111101010100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111101010100B) n10111101010100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111101010100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[623874057339341345000,7076776898414496000000,-74342959790936481000000,220604563910201624000000,-308550174730931428000000,269672845865241202000000,-126329248447501954000000,21862979895452932000000,0,0,0,0,0,0,0,5812734494936462080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101010100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101010100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111101010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3616),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101010101W : Witness := #[(0,375788249973),(4,312105875013),(9,312105875013)]
def n10111101010101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101010101W
theorem n10111101010101V : n10111101010101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111101010101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111101010101B) n10111101010101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111101010101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1245333317130763173000,-5455960674046362000000,0,19111491150546042000000,-9555745575273021000000,0,-9555745575273021000000,19111491150546042000000,-9555745575273021000000,0,0,0,0,0,0,4968987699141970920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101010101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3616),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110101010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111101010100T n10111101010101T
theorem n1011110101010V : n1011110101010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110101010B := by
  change _ ∧ n10111101010100T.valid _ _ (n1011110101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111101010101T.valid _ _ (n1011110101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111101010100B := by funext i; fin_cases i <;> rfl
  have R : n1011110101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111101010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101010100V,n10111101010101V⟩

def n1011110101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3616,3648),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110101011W : Witness := #[(0,366200881906),(4,316899559047),(9,316899559047)]
def n1011110101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110101011W
theorem n1011110101011V : n1011110101011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011110101011B) n1011110101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-122468000000,428638000000,-642957000000,520489000000,-214319000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011110101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1094229584565154213000,-5069508248308001000000,9702513799341999000000,-38810055197367996000000,135835193190787986000000,-203752789786181979000000,164942734588813983000000,-67917596595393993000000,9702513799341999000000,0,0,0,0,0,0,5045307175657839480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011110101010T n1011110101011T
theorem n101111010101V : n101111010101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111010101B := by
  change _ ∧ n1011110101010T.valid _ _ (n101111010101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110101011T.valid _ _ (n101111010101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111010101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011110101010B := by funext i; fin_cases i <;> rfl
  have R : n101111010101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011110101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110101010V,n1011110101011V⟩

def n10111101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101111010100T n101111010101T
theorem n10111101010V : n10111101010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111101010B := by
  change _ ∧ n101111010100T.valid _ _ (n10111101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111010101T.valid _ _ (n10111101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101111010100B := by funext i; fin_cases i <;> rfl
  have R : n10111101010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101111010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010100V,n101111010101V⟩

def n10111101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101011W : Witness := #[(0,361075602532),(4,319462198734),(9,319462198734)]
def n10111101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101011W
theorem n10111101011V : n10111101011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111101011B) n10111101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-91851000000,244936000000,-244936000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1013451540119918986000,-4862915924661122000000,9780974138638878000000,-29342922415916634000000,78247793109111024000000,-78247793109111024000000,39123896554555512000000,-9780974138638878000000,0,0,0,0,0,0,0,5086106552092216560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111101010T n10111101011T
theorem n1011110101V : n1011110101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110101B := by
  change _ ∧ n10111101010T.valid _ _ (n1011110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111101011T.valid _ _ (n1011110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111101010B := by funext i; fin_cases i <;> rfl
  have R : n1011110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101010V,n10111101011V⟩

def n101111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110100T n1011110101T
theorem n101111010V : n101111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111010B := by
  change _ ∧ n1011110100T.valid _ _ (n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110101T.valid _ _ (n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110100B := by funext i; fin_cases i <;> rfl
  have R : n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100V,n1011110101V⟩

def n101111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011W : Witness := #[(0,355221911776),(4,322389044112),(9,322389044112)]
def n101111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111011W
theorem n101111011V : n101111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101111011B) n101111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-91851000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[921193214758076848000,-4626962430822896000000,9870585363577104000000,-29611756090731312000000,69094097545039728000000,-49352926817885520000000,9870585363577104000000,0,0,0,0,0,0,0,0,5132704389060094080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111010T n101111011T
theorem n10111101V : n10111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111101B := by
  change _ ∧ n101111010T.valid _ _ (n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111011T.valid _ _ (n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111010B := by funext i; fin_cases i <;> rfl
  have R : n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010V,n101111011V⟩

end HTTrees.Section8.CertJ5R6
