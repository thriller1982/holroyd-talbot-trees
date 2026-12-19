module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10101111111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111111101W : Witness := #[(0,344425994628),(5,327787002686),(14,323885764682),(15,3901238004)]
def n10101111111101T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101111111101W
theorem n10101111111101V : n10101111111101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n10101111111101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n10101111111101B) n10101111111101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1220865442829298557476,-4386857104662738000000,0,10035854661237262000000,10035854661237262000000,-10035854661237262000000,0,0,0,0,0,0,0,0,0,5156533437779772880000],#[1340309646797766557476,-4386857104662738000000,0,0,40143418644949048000000,-40143418644949048000000,10035854661237262000000,0,0,0,0,0,0,0,0,5156533437779772880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101111111101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101111111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1010111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111111W : Witness := #[(0,344425994628),(5,327787002686),(14,323885764682),(15,3901238004)]
def n1010111111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010111111111W
theorem n1010111111111V : n1010111111111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1010111111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1010111111111B) n1010111111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1220865442829298557476,-4386857104662738000000,0,10035854661237262000000,10035854661237262000000,-10035854661237262000000,0,0,0,0,0,0,0,0,0,5156533437779772880000],#[1340309646797766557476,-4386857104662738000000,0,0,40143418644949048000000,-40143418644949048000000,10035854661237262000000,0,0,0,0,0,0,0,0,5156533437779772880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010111111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010111111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(0,2048),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110W : Witness := #[(0,90187867286),(2,458728806411),(12,451083326304)]
def n10110T : GridCover (Fin System.j7.ncut) Witness := .leaf n10110W
theorem n10110V : n10110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n10110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n10110B) n10110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[999556437999354344864,3395159474512968463580,-13576736537013549000000,13810818201449568000000,0,0,0,0,0,0,0,0,0,0,0,0],#[999556437999354344864,3395159474512968463580,-13576736537013549000000,13810818201449568000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,1024),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110W : Witness := #[(0,28044020726),(2,95953138066),(3,26178229),(6,291992220993),(7,291992220993),(9,291992220993)]
def n101110T : GridCover (Fin System.j7.ncut) Witness := .leaf n101110W
theorem n101110V : n101110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n101110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n101110B) n101110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[310164580243014744000,-343603977462657465520,2937797228166722000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[310966079080307744000,-343603977462657465520,2937797228166722000000,-8939925830142681000000,8939925830142681000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(1024,2048),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000W : Witness := #[(0,28850698738),(2,487416771480),(12,483732529782)]
def n101111000T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111000W
theorem n101111000V : n101111000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n101111000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n101111000B) n101111000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0],#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,1536),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110010W : Witness := #[(0,16538897072),(2,137120866578),(3,2037320028),(6,281434305441),(7,281434305441),(9,281434305441)]
def n1011110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011110010W
theorem n1011110010V : n1011110010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1011110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1011110010B) n1011110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[132157616634773168000,-539772373550051610160,4198229572018626000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[194534243932049168000,-539772373550051610160,4198229572018626000000,-17233348259374194000000,25850022389061291000000,-8616674129687097000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011110010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100110000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,1792),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110000W : Witness := #[(0,25559309687),(2,351105966491),(3,7343167422),(7,153997889100),(8,153997889100),(9,153997889100),(10,153997889100)]
def n10111100110000T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111100110000W
theorem n10111100110000V : n10111100110000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n10111100110000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n10111100110000B) n10111100110000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[98916326643222368600,-989260431445591754020,6034858005480247000000,-4714953370574700000000,4714953370574700000000,0,0,0,0,0,0,0,0,0,0,0],#[323742083602596368600,-989260431445591754020,6034858005480247000000,-33004673594022900000000,66009347188045800000000,-42434580335172300000000,9429906741149400000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111100110000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111100110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111001100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100010W : Witness := #[(0,34145288669),(2,340926097934),(3,11372703514),(7,153388977471),(8,153388977471),(9,153388977471),(10,153388977471)]
def n101111001100010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111001100010W
theorem n101111001100010V : n101111001100010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n101111001100010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n101111001100010B) n101111001100010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[92912517069796206786,-1146972790082919589480,5741824017215671000000,0,-4696310323229607000000,4696310323229607000000,0,0,0,0,0,0,0,0,0,0],#[441110580557934206786,-1146972790082919589480,1045513693986064000000,-9392620646459214000000,23481551616148035000000,-9392620646459214000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111001100010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111001100010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100110001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3712),(1792,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110001100W : Witness := #[(0,11765320417),(2,517601740639),(12,470632938944)]
def n10111100110001100T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111100110001100W
theorem n10111100110001100V : n10111100110001100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n10111100110001100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n10111100110001100B) n10111100110001100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[130370392367655321104,5600242958685102325420,-27380693581801081000000,28818737383296896000000,28818737383296896000000,-43228106074945344000000,14409368691648448000000,0,0,0,0,0,0,0,0,0],#[130370392367655321104,5600242958685102325420,-27380693581801081000000,28818737383296896000000,28818737383296896000000,-43228106074945344000000,14409368691648448000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111100110001100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111100110001100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111001100011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1792,1920),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100011010W : Witness := #[(0,26115110693),(2,341189296061),(5,13047386062),(7,151650205281),(8,151650205281),(9,151650205281),(10,151650205281),(15,13047386062)]
def n101111001100011010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111001100011010W
theorem n101111001100011010V : n101111001100011010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n101111001100011010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n101111001100011010B) n101111001100011010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-91851000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,183702000000,0,-214319000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[113665331080884264738,-1348426775033107599420,6202590161471514000000,-5841489792269139000000,7439377068510155000000,-1997359095301270000000,399471819060254000000,0,0,0,0,0,0,0,0,0],#[513137150141138264738,-1348426775033107599420,5004174704290752000000,-34747763766345492000000,83575338031590786000000,-72442417759747433000000,29855805105831532000000,-5042546154148631000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111001100011010W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111001100011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R1
