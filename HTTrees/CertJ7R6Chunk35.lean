module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1111100110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2560,3072),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100110100W : Witness := #[(0,21432330957),(2,438770687085),(12,539796981958)]
def n1111100110100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100110100W
theorem n1111100110100V : n1111100110100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100110100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1111100110100B) n1111100110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0],#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111100110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2560,3072),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100110101W : Witness := #[(0,375536601054),(5,312231699473),(14,303705442894),(15,8526256579)]
def n1111100110101T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100110101W
theorem n1111100110101V : n1111100110101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100110101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1111100110101B) n1111100110101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,61234000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1193456048965960337318,-5872129912535159000000,9559597942764841000000,-9559597942764841000000,19119195885529682000000,-9559597942764841000000,0,0,0,0,0,0,0,0,0,4835245763444510960000],#[1454504446645203337318,-5872129912535159000000,0,19119195885529682000000,0,-19119195885529682000000,9559597942764841000000,0,0,0,0,0,0,0,0,4835245763444510960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100110101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011011W : Witness := #[(0,379046982421),(5,288148474102),(7,11164017344),(8,11164017344),(9,11164017344),(10,11164017344),(14,288148474102)]
def n111110011011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110011011W
theorem n111110011011V : n111110011011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110011011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n111110011011B) n111110011011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,214319000000,-244936000000,91851000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1505547284090476103636,-5709053652955355320000,-683617438042496000000,17986292382183116000000,-8822241831580934000000,0,0,0,0,0,0,0,0,0,0,4587565752422085680000],#[1505547284090476103636,-5709053652955355320000,-10189476707665926000000,62781118978130282000000,-70236125933626224000000,26124916775721554000000,0,0,0,0,0,0,0,0,0,4587565752422085680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110011011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100111W : Witness := #[(0,340298133667),(5,329850933167),(14,295653865522),(15,34197067645)]
def n1111100111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100111W
theorem n1111100111V : n1111100111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1111100111B) n1111100111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[493878741357206498922,4363785317617461000000,-30297138062322117000000,50495230103870195000000,-20198092041548078000000,0,0,0,0,0,0,0,0,0,0,4707057888357278480000],#[1540890361444171498922,-5735260703156578000000,-10099046020774039000000,60594276124644234000000,-60594276124644234000000,20198092041548078000000,0,0,0,0,0,0,0,0,0,4707057888357278480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110100W : Witness := #[(0,61737828427),(2,439459606405),(12,498802565168)]
def n111110100T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110100W
theorem n111110100V : n111110100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n111110100B) n111110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[684231663971428660688,6791205599734249220900,-32360579643944083000000,45815514413245968000000,-15271838137748656000000,0,0,0,0,0,0,0,0,0,0,0],#[684231663971428660688,6791205599734249220900,-32360579643944083000000,45815514413245968000000,-15271838137748656000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111101010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101010000W : Witness := #[(0,21432330957),(2,438770687085),(12,539796981958)]
def n1111101010000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111101010000W
theorem n1111101010000V : n1111101010000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111101010000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1111101010000B) n1111101010000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0],#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111101010000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111101010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11111010100010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(3072,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111010100010000W : Witness := #[(0,225741148319),(5,256597583049),(12,261063685584),(14,244467414672),(15,12130168377)]
def n11111010100010000T : GridCover (Fin System.j7.ncut) Witness := .leaf n11111010100010000W
theorem n11111010100010000V : n11111010100010000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111010100010000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n11111010100010000B) n11111010100010000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0,-61234,27861470000,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[33405459025189515878,4729223839293992480000,-32108686107415407000000,72073620415042047000000,-64217372214830814000000,32108686107415407000000,-7992986861525328000000,0,0,0,0,0,0,0,0,3892126594206564480000],#[404794824223798515878,4729223839293992480000,-39964934307626640000000,87786116815464513000000,-64217372214830814000000,16396189706992941000000,-136738661314095000000,0,0,0,0,0,0,0,0,3892126594206564480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11111010100010000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11111010100010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11111010100010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(3072,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111010100010001W : Witness := #[(0,362968409715),(5,318515795143),(14,302825157460),(15,15690637683)]
def n11111010100010001T : GridCover (Fin System.j7.ncut) Witness := .leaf n11111010100010001W
theorem n11111010100010001V : n11111010100010001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111010100010001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n11111010100010001B) n11111010100010001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[955129710297214364538,-5723744027137386000000,9751998099893231000000,0,-9751998099893231000000,19503996199786462000000,-9751998099893231000000,0,0,0,0,0,0,0,0,4821230879895466400000],#[1435529964237625364538,-5723744027137386000000,0,19503996199786462000000,-19503996199786462000000,29255994299679693000000,-29255994299679693000000,9751998099893231000000,0,0,0,0,0,0,0,4821230879895466400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11111010100010001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11111010100010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111101010001001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(3072,3328),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101010001001W : Witness := #[(0,364415184652),(5,317792407674),(14,310277059629),(15,7515348045)]
def n1111101010001001T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111101010001001W
theorem n1111101010001001V : n1111101010001001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111101010001001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1111101010001001B) n1111101010001001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,30617000000,-91851000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,30617000000,-91851000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1023852557435158736284,-5373296872795142000000,9729850145754858000000,-9729850145754858000000,19459700291509716000000,-9729850145754858000000,0,0,0,0,0,0,0,0,0,4939871422023768360000],#[1253949968528923736284,-5373296872795142000000,9729850145754858000000,-29189550437264574000000,77838801166038864000000,-68108951020284006000000,19459700291509716000000,0,0,0,0,0,0,0,0,4939871422023768360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111101010001001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111101010001001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110101000101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(3328,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110101000101W : Witness := #[(0,364415184652),(5,317792407674),(14,310277059629),(15,7515348045)]
def n111110101000101T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110101000101W
theorem n111110101000101V : n111110101000101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110101000101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n111110101000101B) n111110101000101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,30617000000,-91851000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,30617000000,-91851000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1023852557435158736284,-5373296872795142000000,9729850145754858000000,-9729850145754858000000,19459700291509716000000,-9729850145754858000000,0,0,0,0,0,0,0,0,0,4939871422023768360000],#[1253949968528923736284,-5373296872795142000000,9729850145754858000000,-29189550437264574000000,77838801166038864000000,-68108951020284006000000,19459700291509716000000,0,0,0,0,0,0,0,0,4939871422023768360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110101000101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110101000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R6
