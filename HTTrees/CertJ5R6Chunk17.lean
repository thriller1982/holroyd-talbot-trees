module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011000W : Witness := #[(1,224037509961),(2,220786642029),(3,185058616003),(7,185058616003),(8,185058616003)]
def n10111011000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111011000W
theorem n10111011000V : n10111011000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111011000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111011000B) n10111011000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111011000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[60552911668426742580,4238842830673663159620,-21569873611817362000000,22663758584655404000000,28329698230819255000000,-50993456815474659000000,28329698230819255000000,-5665939646163851000000,0,0,0,0,0,0,0,2332181190441818580000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111011000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1280,1344)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110010W : Witness := #[(1,266114306862),(2,78312061713),(3,218524543808),(6,218524543808),(8,218524543808)]
def n101110110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110010W
theorem n101110110010V : n101110110010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110110010B) n101110110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[52964618639447838360,1129721930292189645140,-4292885564302615000000,0,6690565957769536000000,13381131915539072000000,-20071697873308608000000,6690565957769536000000,0,0,0,0,0,0,0,2770191389285910360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1344,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110011W : Witness := #[(1,59020968842),(6,313659677053),(8,313659677053),(9,313659677053)]
def n101110110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110011W
theorem n101110110011V : n101110110011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110110011B) n101110110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1061307340129953642760,-852309159068034910000,-9603318332331701000000,-9603318332331701000000,86429864990985309000000,-76826546658653608000000,19206636664663402000000,0,0,0,0,0,0,0,0,5608120833844559280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110110010T n101110110011T
theorem n10111011001V : n10111011001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111011001B := by
  change _ ∧ n101110110010T.valid _ _ (n10111011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110110011T.valid _ _ (n10111011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110110010B := by funext i; fin_cases i <;> rfl
  have R : n10111011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110010V,n101110110011V⟩

def n1011101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111011000T n10111011001T
theorem n1011101100V : n1011101100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011101100B := by
  change _ ∧ n10111011000T.valid _ _ (n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011001T.valid _ _ (n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111011000B := by funext i; fin_cases i <;> rfl
  have R : n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111011000V,n10111011001V⟩

def n101110110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1408,1472)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110100W : Witness := #[(1,124045458574),(2,45371816774),(7,276860908217),(8,276860908217),(9,276860908217)]
def n101110110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110100W
theorem n101110110100V : n101110110100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110110100B) n101110110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[82833882986502149720,8625777321063298145720,-40994103220229887000000,25429951280639667000000,110196455549438557000000,-161056358110717891000000,84766504268798890000000,-16953300853759778000000,0,0,0,0,0,0,0,5699144155731996000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1472,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110101W : Witness := #[(4,114545360665),(7,256969759556),(8,256969759556),(9,371515120222)]
def n101110110101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110101W
theorem n101110110101V : n101110110101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110110101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110110101B) n101110110101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110110101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[371860164929104855000,7201077575263026000000,-47205858769956312000000,74315823462445390000000,-7867643128326052000000,-16588858769956312000000,-2653462794206714000000,3507035307510922000000,0,0,0,0,0,0,0,5914832786635226480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110101W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110110100T n101110110101T
theorem n10111011010V : n10111011010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111011010B := by
  change _ ∧ n101110110100T.valid _ _ (n10111011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110110101T.valid _ _ (n10111011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110110100B := by funext i; fin_cases i <;> rfl
  have R : n10111011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110100V,n101110110101V⟩

def n101110110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1408,1472)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110110W : Witness := #[(4,59634569983),(6,293576953345),(8,293576953345),(9,353211523328)]
def n101110110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110110W
theorem n101110110110V : n101110110110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110110110B) n101110110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1091157459869485121000,-1333186521646493150000,-8988445580563865000000,-7162613951394354000000,80896010225074785000000,-68255901386171898000000,12499396273619197000000,1825831629169511000000,0,0,0,0,0,0,0,5623424149061355520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1472,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110111W : Witness := #[(4,105015848592),(7,263322767605),(8,263322767605),(9,368338616197)]
def n101110110111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110111W
theorem n101110110111V : n101110110111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110110111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110110111B) n101110110111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-122468000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110110111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[496690861607670904000,7139507397746451000000,-56435072230335995000000,127362838109116803000000,-133793378581799331000000,130530153175639817000000,-87004117060487128000000,22554846824207098000000,0,0,0,0,0,0,0,5864260174293845480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110110110T n101110110111T
theorem n10111011011V : n10111011011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111011011B := by
  change _ ∧ n101110110110T.valid _ _ (n10111011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110110111T.valid _ _ (n10111011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110110110B := by funext i; fin_cases i <;> rfl
  have R : n10111011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110110V,n101110110111V⟩

def n1011101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111011010T n10111011011T
theorem n1011101101V : n1011101101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011101101B := by
  change _ ∧ n10111011010T.valid _ _ (n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011011T.valid _ _ (n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111011010B := by funext i; fin_cases i <;> rfl
  have R : n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111011010V,n10111011011V⟩

def n101110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101100T n1011101101T
theorem n101110110V : n101110110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110110B := by
  change _ ∧ n1011101100T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101101T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101100B := by funext i; fin_cases i <;> rfl
  have R : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101100V,n1011101101V⟩

end HTTrees.Section8.CertJ5R6
