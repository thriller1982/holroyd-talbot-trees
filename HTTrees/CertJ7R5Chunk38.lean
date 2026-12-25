module

public import HTTrees.Section8ReplaySelectedBool

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111110011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011011W : Witness := #[(0,377809749001),(5,294963150581),(7,8065987459),(8,8065987459),(9,8065987459),(10,8065987459),(14,294963150581)]
def n111110011011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110011011W
theorem n111110011011V : n111110011011T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111110011011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111110011011B) n111110011011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,214319000000,-244936000000,91851000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1509362998913998652640,-5630339196603433330000,-493912676064406000000,18308729900709157000000,-9030886781338477000000,0,0,0,0,0,0,0,0,0,0,4696061126296008040000],#[1509362998913998652640,-5630339196603433330000,-10018712133467289000000,63957076483465948000000,-72000137912675613000000,26845704005983228000000,0,0,0,0,0,0,0,0,0,4696061126296008040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110011011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1111100111V : n1111100111T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1111100111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1111100111B) n1111100111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[584770155544172849922,4363785317617461000000,-30297138062322117000000,50495230103870195000000,-20198092041548078000000,0,0,0,0,0,0,0,0,0,0,4707057888357278480000],#[1631781775631137849922,-5735260703156578000000,-10099046020774039000000,60594276124644234000000,-60594276124644234000000,20198092041548078000000,0,0,0,0,0,0,0,0,0,4707057888357278480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
def n111110100W : Witness := #[(0,52337168022),(2,454689815731),(12,492973016247)]
def n111110100T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110100W
theorem n111110100V : n111110100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111110100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111110100B) n111110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0],#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
def n1111101010000W : Witness := #[(0,10795721580),(2,459141186351),(12,530063092069)]
def n1111101010000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111101010000W
theorem n1111101010000V : n1111101010000T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1111101010000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1111101010000B) n1111101010000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[119620346073199566854,8663685082540818886780,-50858241056997725000000,97373650139259438000000,-64915766759506292000000,16228941689876573000000,0,0,0,0,0,0,0,0,0,0],#[119620346073199566854,8663685082540818886780,-50858241056997725000000,97373650139259438000000,-64915766759506292000000,16228941689876573000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n1111101010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101010001W : Witness := #[(0,360155862087),(5,319922068957),(14,305186455278),(15,14735613679)]
def n1111101010001T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111101010001W
theorem n1111101010001V : n1111101010001T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1111101010001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1111101010001B) n1111101010001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1004321730950850165062,-5562623250874148000000,9795053985256469000000,-9795053985256469000000,19590107970512938000000,-9795053985256469000000,0,0,0,0,0,0,0,0,0,4858824724648193520000],#[1455482014960793165062,-5562623250874148000000,0,9795053985256469000000,19590107970512938000000,-29385161955769407000000,9795053985256469000000,0,0,0,0,0,0,0,0,4858824724648193520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111101010001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111101010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110101001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110101001W : Witness := #[(0,378051579091),(5,310974210454),(14,310974210454)]
def n111110101001T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110101001W
theorem n111110101001V : n111110101001T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111110101001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111110101001B) n111110101001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1366675826544209633764,-5547192075799265000000,0,19042194802940236000000,-9521097401470118000000,0,0,0,0,0,0,0,0,0,0,4950970648764461360000],#[1366675826544209633764,-5547192075799265000000,0,19042194802940236000000,-9521097401470118000000,0,0,0,0,0,0,0,0,0,0,4950970648764461360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110101001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11111010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3584,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111010101W : Witness := #[(0,378051579091),(5,310974210454),(14,310974210454)]
def n11111010101T : GridCover (Fin System.j7.ncut) Witness := .leaf n11111010101W
theorem n11111010101V : n11111010101T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n11111010101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n11111010101B) n11111010101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1366675826544209633764,-5547192075799265000000,0,19042194802940236000000,-9521097401470118000000,0,0,0,0,0,0,0,0,0,0,4950970648764461360000],#[1366675826544209633764,-5547192075799265000000,0,19042194802940236000000,-9521097401470118000000,0,0,0,0,0,0,0,0,0,0,4950970648764461360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11111010101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11111010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101011W : Witness := #[(0,331183874175),(5,334408062912),(14,311178269336),(15,23229793576)]
def n1111101011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111101011W
theorem n1111101011V : n1111101011T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1111101011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1111101011B) n1111101011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-153085000000,336787000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-153085000000,336787000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[503981580445152676592,5419056791184025000000,-30715714986530112000000,51192858310883520000000,-20477143324353408000000,0,0,0,0,0,0,0,0,0,0,4954219437575362240000],#[1215208170361544676592,5419056791184025000000,-51192858310883520000000,112624288283943744000000,-81908573297413632000000,20477143324353408000000,0,0,0,0,0,0,0,0,0,4954219437575362240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111101011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110110W : Witness := #[(0,52337168022),(2,454689815731),(12,492973016247)]
def n111110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110110W
theorem n111110110V : n111110110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111110110B) n111110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0],#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110111W : Witness := #[(0,339305469609),(5,273317051801),(6,38020142263),(7,38020142263),(9,38020142263),(14,273317051801)]
def n111110111T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110111W
theorem n111110111V : n111110111T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111110111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111110111B) n111110111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1279136653486871443566,-4875459549261709865000,0,16736296349982434000000,-8368148174991217000000,0,0,0,0,0,0,0,0,0,0,4351437050995432840000],#[1279136653486871443566,-4875459549261709865000,-2328125391332542000000,28596632611972464000000,-26268507220639922000000,8368148174991217000000,0,0,0,0,0,0,0,0,0,4351437050995432840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R5
