module

public import HTTrees.Section8ReplaySelectedBool

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1110101110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110001W : Witness := #[(5,66042231456),(6,216978884272),(9,216978884272),(11,216978884272),(14,244234921624),(15,38786194103)]
def n1110101110001T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101110001W
theorem n1110101110001V : n1110101110001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110101110001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1110101110001B) n1110101110001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[482163624032132692882,-804835256353623720000,-4621227499298089000000,11264469999053913000000,10687272500671294000000,-8665257500213559000000,0,0,0,0,0,0,0,0,0,3888425109588244160000],#[1669680528883683692882,-804835256353623720000,-28594984999481031000000,59211984999419797000000,-4621227499298089000000,-25995772500640677000000,8665257500213559000000,0,0,0,0,0,0,0,0,3888425109588244160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101110001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111010111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111001W : Witness := #[(0,342404726963),(5,328797636518),(14,311749613629),(15,17048022889)]
def n111010111001T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010111001W
theorem n111010111001V : n111010111001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010111001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111010111001B) n111010111001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1116679461964385718788,-4962722081247777000000,0,20133594474543212000000,-10066797237271606000000,0,0,0,0,0,0,0,0,0,0,4963315718649128360000],#[1638638778756898718788,-4962722081247777000000,-10066797237271606000000,40267188949086424000000,-20133594474543212000000,0,0,0,0,0,0,0,0,0,0,4963315718649128360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010111001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11101011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3584,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101011101W : Witness := #[(0,342404726963),(5,328797636518),(14,311749613629),(15,17048022889)]
def n11101011101T : GridCover (Fin System.j7.ncut) Witness := .leaf n11101011101W
theorem n11101011101V : n11101011101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101011101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n11101011101B) n11101011101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1116679461964385718788,-4962722081247777000000,0,20133594474543212000000,-10066797237271606000000,0,0,0,0,0,0,0,0,0,0,4963315718649128360000],#[1638638778756898718788,-4962722081247777000000,-10066797237271606000000,40267188949086424000000,-20133594474543212000000,0,0,0,0,0,0,0,0,0,0,4963315718649128360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11101011101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11101011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101111W : Witness := #[(0,309099385113),(5,345450307444),(14,301233827673),(15,44216479771)]
def n1110101111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101111W
theorem n1110101111V : n1110101111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110101111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1110101111B) n1110101111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-183702000000,398021000000,-275553000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-183702000000,398021000000,-275553000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[464140255399126856104,5597995509645279000000,-31729956189038844000000,52883260315064740000000,-21153304126025896000000,0,0,0,0,0,0,0,0,0,0,4795895572969405320000],#[1817916216547833856104,5597995509645279000000,-63459912378077688000000,137496476819168324000000,-95189868567116532000000,21153304126025896000000,0,0,0,0,0,0,0,0,0,4795895572969405320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011000W : Witness := #[(0,28850698738),(2,487416771480),(12,483732529782)]
def n111011000T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011000W
theorem n111011000V : n111011000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111011000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111011000B) n111011000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0],#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110010W : Witness := #[(4,77378755330),(6,131263126025),(9,131263126025),(10,158315831967),(11,289578957992),(14,53884370695),(16,158315831967)]
def n1110110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110110010W
theorem n1110110010V : n1110110010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1110110010B) n1110110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,30617000000,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[223296956612054505092,7977641683272636625000,-31554217821313250000000,33203995598882065000000,-6496933604902454000000,0,0,0,0,0,0,0,0,0,0,3378405474549276080000],#[223296956612054505092,4678086128135006625000,-38661533877129080000000,87221734419671050000000,-55776461721814219000000,10515816734409879000000,0,0,0,0,0,0,0,0,0,3378405474549276080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110110010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110011W : Witness := #[(0,241693140503),(5,110466437489),(10,179124661506),(11,179124661506),(14,110466437489),(16,179124661506)]
def n1110110011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110110011W
theorem n1110110011V : n1110110011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110110011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1110110011B) n1110110011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[0,0,30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[568693200350759662170,7079636066969649000000,-25319189961917521000000,19834930200588319000000,0,0,0,0,0,0,0,0,0,0,0,4610533552523555800000],#[568693200350759662170,315334233768223000000,-15172737212115382000000,41771969245905127000000,-19834930200588319000000,0,0,0,0,0,0,0,0,0,0,4610533552523555800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110110011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011010W : Witness := #[(0,28850698738),(2,487416771480),(12,483732529782)]
def n111011010T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011010W
theorem n111011010V : n111011010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111011010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111011010B) n111011010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0],#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011011W : Witness := #[(0,300944664468),(5,349527667766),(14,266844309851),(15,82683357915)]
def n111011011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011011W
theorem n111011011V : n111011011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111011011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111011011B) n111011011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[125664350409611008756,4128192700533244000000,-21402977207983244000000,32104465811974866000000,-10701488603991622000000,0,0,0,0,0,0,0,0,0,0,4248385562048194840000],#[2657180719693166008756,-6573295903458378000000,-21402977207983244000000,74910420227941354000000,-53507443019958110000000,10701488603991622000000,0,0,0,0,0,0,0,0,0,4248385562048194840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011100W : Witness := #[(0,28850698738),(2,487416771480),(12,483732529782)]
def n111011100T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011100W
theorem n111011100V : n111011100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111011100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111011100B) n111011100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0],#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R1
