module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000W : Witness := #[(1,218537772239),(2,214171596239),(3,189096877174),(7,189096877174),(8,189096877174)]
def n10111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111000W
theorem n10111000V : n10111000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111000B) n10111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[185176155195262293420,4148971248165368173420,-22390603680132327000000,34737474530618148000000,-11579158176872716000000,0,0,0,0,0,0,0,0,0,0,2274930130698097420000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010W : Witness := #[(1,219692339953),(2,226181132198),(3,184708842616),(7,184708842616),(8,184708842616)]
def n101110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110010W
theorem n101110010V : n101110010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110010B) n101110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[106985348957842112340,4041779631058940688440,-21351165447364194000000,28276153171870360000000,5655230634374072000000,-16965691903122216000000,5655230634374072000000,0,0,0,0,0,0,0,0,2286948926595940340000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110W : Witness := #[(1,219692339953),(2,226181132198),(3,184708842616),(7,184708842616),(8,184708842616)]
def n1011100110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011100110W
theorem n1011100110V : n1011100110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011100110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011100110B) n1011100110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011100110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[106985348957842112340,4041779631058940688440,-21351165447364194000000,28276153171870360000000,5655230634374072000000,-16965691903122216000000,5655230634374072000000,0,0,0,0,0,0,0,0,2286948926595940340000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011100110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011100110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001110W : Witness := #[(1,224037509961),(2,220786642029),(3,185058616003),(7,185058616003),(8,185058616003)]
def n10111001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001110W
theorem n10111001110V : n10111001110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111001110B) n10111001110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111001110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[60552911668426742580,4238842830673663159620,-21569873611817362000000,22663758584655404000000,28329698230819255000000,-50993456815474659000000,28329698230819255000000,-5665939646163851000000,0,0,0,0,0,0,0,2332181190441818580000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1408,1472)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011110W : Witness := #[(1,119860233193),(2,63362935757),(7,272258943683),(8,272258943683),(9,272258943683)]
def n101110011110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110011110W
theorem n101110011110V : n101110011110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110011110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110011110B) n101110011110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,91851000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110011110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[106659030573707399540,8194902053719091731460,-39738777389639986000000,33343008314969644000000,66686016629939288000000,-83357520787424110000000,25007256236227233000000,0,0,0,0,0,0,0,0,5582309739233881260000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110011110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110011110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1472,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011111W : Witness := #[(1,108552750941),(4,23646913569),(7,281384473974),(8,281384473974),(9,305031387543)]
def n101110011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110011111W
theorem n101110011111V : n101110011111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110011111B) n101110011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,-30617000000,153085000000,-183702000000,61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[70915395476336269980,9235982960306566000000,-51690890637971748000000,86875481949361653000000,-52414888190713821000000,55310878401682113000000,-56034875954424186000000,18678291984808062000000,0,0,0,0,0,0,0,5986366171740699100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110011110T n101110011111T
theorem n10111001111V : n10111001111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111001111B := by
  change _ ∧ n101110011110T.valid _ _ (n10111001111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110011111T.valid _ _ (n10111001111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110011110B := by funext i; fin_cases i <;> rfl
  have R : n10111001111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110011110V,n101110011111V⟩

def n1011100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111001110T n10111001111T
theorem n1011100111V : n1011100111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011100111B := by
  change _ ∧ n10111001110T.valid _ _ (n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001111T.valid _ _ (n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001110B := by funext i; fin_cases i <;> rfl
  have R : n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001110V,n10111001111V⟩

def n101110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100110T n1011100111T
theorem n101110011V : n101110011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110011B := by
  change _ ∧ n1011100110T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100111T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100110B := by funext i; fin_cases i <;> rfl
  have R : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110V,n1011100111V⟩

def n10111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110010T n101110011T
theorem n10111001V : n10111001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111001B := by
  change _ ∧ n101110010T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110011T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110010B := by funext i; fin_cases i <;> rfl
  have R : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010V,n101110011V⟩

def n1011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111000T n10111001T
theorem n1011100V : n1011100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011100B := by
  change _ ∧ n10111000T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111000B := by funext i; fin_cases i <;> rfl
  have R : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111000V,n10111001V⟩

end HTTrees.Section8.CertJ5R6
