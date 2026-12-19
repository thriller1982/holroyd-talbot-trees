module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1110001010101000000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3556),(2048,2056)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010101000000W : Witness := #[(0,197053374562),(4,233261416557),(5,168211896162),(7,168211896162),(9,233261416557)]
def n1110001010101000000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001010101000000W
theorem n1110001010101000000V : n1110001010101000000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010101000000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1110001010101000000B) n1110001010101000000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-642957000000,642957000000,-642957000000,642957000000,-459255000000,183702000000,-30617000000,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1110001010101000000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1918701301057807000,2196226278009783880000,-10300287249583908000000,-1166901292924524000000,64960245956361687000000,-115294780911356703000000,129578310492808041000000,-129578310492808041000000,115294780911356703000000,-77252154371879310000000,30900861748751724000000,-5150143624791954000000,0,0,0,3713717691177347880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001010101000000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001010101000000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010101000001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3556,3560),(2048,2056)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010101000001W : Witness := #[(0,196607057334),(4,232819239550),(5,168877231782),(7,168877231782),(9,232819239550)]
def n1110001010101000001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001010101000001W
theorem n1110001010101000001V : n1110001010101000001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010101000001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1110001010101000001B) n1110001010101000001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,398021000000,-428638000000,0,428638000000,-428638000000,183702000000,-30617000000,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-91851000000,367404000000,-581723000000,459255000000,-183702000000,30617000000,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1110001010101000001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1108448462519086000,2215987273740607680000,-10341028410938988000000,-1255089301803782000000,60088458013801072000000,-72387198876572916000000,-21384679971907050000000,157925918764201116000000,-207823505365317566000000,137946485092352214000000,-47939874149283594000000,7128226657302350000000,0,0,0,3706677861797222000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001010101000001W 30616999999938766000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001010101000001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000101010100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3560),(2048,2056)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010100000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110001010101000000T n1110001010101000001T
theorem n111000101010100000V : n111000101010100000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101010100000B := by
  change _ ∧ n1110001010101000000T.valid _ _ (n111000101010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001010101000001T.valid _ _ (n111000101010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110001010101000000B := by funext i; fin_cases i <;> rfl
  have R : n111000101010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001010101000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010101000000V,n1110001010101000001V⟩

def n111000101010100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3560),(2056,2064)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010100001W : Witness := #[(0,360327205667),(4,319836397167),(9,319836397167)]
def n111000101010100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101010100001W
theorem n111000101010100001V : n111000101010100001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101010100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101010100001B) n111000101010100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,398021000000,-428638000000,0,428638000000,-428638000000,183702000000,-30617000000,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-275553000000,1163446000000,-2602445000000,3827125000000,-3765891000000,2479977000000,-1071595000000,275553000000,-30617000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101010100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1001656273786869047000,4959681802443461000000,-88131878748558351000000,372112376938357482000000,-832356632625273315000000,1224053871507754875000000,-1204469009563630797000000,793186908737025159000000,-342735084022171365000000,88131878748558351000000,-9792430972062039000000,0,0,0,0,5092064105472260280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101010100001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101010100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010101010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3560),(2048,2064)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101010000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000101010100000T n111000101010100001T
theorem n11100010101010000V : n11100010101010000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101010000B := by
  change _ ∧ n111000101010100000T.valid _ _ (n11100010101010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101010100001T.valid _ _ (n11100010101010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010101010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000101010100000B := by funext i; fin_cases i <;> rfl
  have R : n11100010101010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000101010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010100000V,n111000101010100001V⟩

def n11100010101010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3560,3568),(2048,2064)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101010001W : Witness := #[(0,376024703608),(4,311987648196),(9,311987648196)]
def n11100010101010001T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010101010001W
theorem n11100010101010001V : n11100010101010001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101010001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010101010001B) n11100010101010001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-122468000000,612340000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-61234000000,214319000000,-275553000000,153085000000,-30617000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010101010001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1249059994413993484000,-5465491765383068000000,0,19104251649633864000000,-9552125824816932000000,0,-19104251649633864000000,66864880773718524000000,-85969132423352388000000,47760629124084660000000,-9552125824816932000000,0,0,0,0,4967105428904804640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010101010001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010101010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3568),(2048,2064)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010101000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010101010000T n11100010101010001T
theorem n1110001010101000V : n1110001010101000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010101000B := by
  change _ ∧ n11100010101010000T.valid _ _ (n1110001010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010101010001T.valid _ _ (n1110001010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010101010000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010101010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101010000V,n11100010101010001V⟩

def n1110001010101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3568),(2064,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010101001W : Witness := #[(0,355027579835),(4,322486210082),(9,322486210082)]
def n1110001010101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001010101001W
theorem n1110001010101001V : n1110001010101001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1110001010101001B) n1110001010101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-122468000000,612340000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-244936000000,918510000000,-1745169000000,2112573000000,-1622701000000,765425000000,-214319000000,30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1110001010101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[918130405299750124000,5254431092291805000000,-78988482352644752000000,296206808822417820000000,-562792936762593858000000,681275660291560986000000,-523298695586271482000000,246839007352014850000000,-69114922058564158000000,9873560294080594000000,0,0,0,0,0,5134251352921908880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001010101001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001010101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000101010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3568),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110001010101000T n1110001010101001T
theorem n111000101010100V : n111000101010100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101010100B := by
  change _ ∧ n1110001010101000T.valid _ _ (n111000101010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001010101001T.valid _ _ (n111000101010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001010101000B := by funext i; fin_cases i <;> rfl
  have R : n111000101010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001010101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010101000V,n1110001010101001V⟩

def n111000101010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3568,3584),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010101W : Witness := #[(0,376756602602),(4,311621698699),(9,311621698699)]
def n111000101010101T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101010101W
theorem n111000101010101V : n111000101010101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101010101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101010101B) n111000101010101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101010101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1260595242573668721000,-5494993515982717000000,0,19081843098134566000000,-9540921549067283000000,0,-9540921549067283000000,28622764647201849000000,-28622764647201849000000,9540921549067283000000,0,0,0,0,0,4961279205514987160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101010101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3584),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000101010100T n111000101010101T
theorem n11100010101010V : n11100010101010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101010B := by
  change _ ∧ n111000101010100T.valid _ _ (n11100010101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101010101T.valid _ _ (n11100010101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000101010100B := by funext i; fin_cases i <;> rfl
  have R : n11100010101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010100V,n111000101010101V⟩

def n11100010101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3584),(2080,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101011W : Witness := #[(0,348529057229),(4,325735471386),(9,325735471386)]
def n11100010101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010101011W
theorem n11100010101011V : n11100010101011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010101011B) n11100010101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,704191000000,-1102212000000,1040978000000,-551106000000,122468000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[815709071819523848000,5615859424119707000000,-69811300491976134000000,229379987330778726000000,-359029545387305832000000,339083459532455508000000,-179514772693652916000000,39892171709700648000000,0,0,0,0,0,0,0,5185982322261084240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010101011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3584),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100010101010T n11100010101011T
theorem n1110001010101V : n1110001010101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010101B := by
  change _ ∧ n11100010101010T.valid _ _ (n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010101011T.valid _ _ (n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100010101010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101010V,n11100010101011V⟩

end HTTrees.Section8.CertJ5R6
