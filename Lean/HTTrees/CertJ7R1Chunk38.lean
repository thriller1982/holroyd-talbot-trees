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

def n1111100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100111W : Witness := #[(0,329569967831),(5,335215016085),(14,299011349678),(15,36203666407)]
def n1111100111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100111W
theorem n1111100111V : n1111100111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1111100111B) n1111100111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[816424460935860425110,4860123778818273000000,-30789834442423335000000,51316390737372225000000,-20526556294948890000000,0,0,0,0,0,0,0,0,0,0,4760511856407489520000],#[1924872115318979425110,-5403154368656172000000,-10263278147474445000000,61579668884846670000000,-61579668884846670000000,20526556294948890000000,0,0,0,0,0,0,0,0,0,4760511856407489520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
def n111110100W : Witness := #[(0,28850698738),(2,487416771480),(12,483732529782)]
def n111110100T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110100W
theorem n111110100V : n111110100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111110100B) n111110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0],#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n111110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110101W : Witness := #[(0,360603212622),(5,319698393689),(14,308853833245),(15,10844560444)]
def n111110101T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110101W
theorem n111110101V : n111110101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111110101B) n111110101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1424694947339130315774,-5386102618173887000000,0,19576411439152226000000,-9788205719576113000000,0,0,0,0,0,0,0,0,0,0,4917212462480325800000],#[1756722854453078315774,-5386102618173887000000,-9788205719576113000000,48941028597880565000000,-39152822878304452000000,9788205719576113000000,0,0,0,0,0,0,0,0,0,4917212462480325800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110110W : Witness := #[(0,28850698738),(2,487416771480),(12,483732529782)]
def n111110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110110W
theorem n111110110V : n111110110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111110110B) n111110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0],#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
def n111110111W : Witness := #[(0,334150408712),(5,276496864179),(6,37618620977),(7,37618620977),(9,37618620977),(14,276496864179)]
def n111110111T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110111W
theorem n111110111V : n111110111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111110111B) n111110111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1531751248234126991114,-4658267021239977335000,0,16931008981136886000000,-8465504490568443000000,0,0,0,0,0,0,0,0,0,0,4402062335095590360000],#[1531751248234126991114,-4658267021239977335000,-2303538636905618000000,28851821427063756000000,-26548282790158138000000,8465504490568443000000,0,0,0,0,0,0,0,0,0,4402062335095590360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n111111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111111000W : Witness := #[(0,28850698738),(2,487416771480),(12,483732529782)]
def n111111000T : GridCover (Fin System.j7.ncut) Witness := .leaf n111111000W
theorem n111111000V : n111111000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111111000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111111000B) n111111000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,25718280000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0],#[319732886382878581012,5772303858687459954400,-29508077300603322000000,44431316593006482000000,-14810438864335494000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111111000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111111001W : Witness := #[(0,322935882681),(5,338532058660),(14,277713079071),(15,60818979589)]
def n111111001T : GridCover (Fin System.j7.ncut) Witness := .leaf n111111001W
theorem n111111001V : n111111001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111111001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n111111001B) n111111001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[578578484928702287560,3998326033505823000000,-20729672079986440000000,31094508119979660000000,-10364836039993220000000,0,0,0,0,0,0,0,0,0,0,4421425497796739640000],#[2440673183005115287560,-6366510006487397000000,-10364836039993220000000,51824180199966100000000,-41459344159972880000000,10364836039993220000000,0,0,0,0,0,0,0,0,0,4421425497796739640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111111001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111101W : Witness := #[(0,393267828213),(5,303366085893),(14,275214212490),(15,28151873403)]
def n11111101T : GridCover (Fin System.j7.ncut) Witness := .leaf n11111101W
theorem n11111101V : n11111101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n11111101B) n11111101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,122468000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,122468000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1817796053347461190038,-7568129923683402000000,9288159451785981000000,0,0,0,0,0,0,0,0,0,0,0,0,4381641442779291600000],#[2679721961327112190038,-16856289375469383000000,37152637807143924000000,-27864478355357943000000,9288159451785981000000,0,0,0,0,0,0,0,0,0,0,4381641442779291600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11111101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111111W : Witness := #[(0,362410090324),(5,318794954838),(14,303395109916),(15,15399844922)]
def n1111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111111W
theorem n1111111V : n1111111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 0 n1111111B) n1111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1426230277339753905908,-5686699371924954000000,9760545132275046000000,0,0,0,0,0,0,0,0,0,0,0,0,4830305001755049440000],#[1897727329316627905908,-5686699371924954000000,0,19521090264550092000000,-9760545132275046000000,0,0,0,0,0,0,0,0,0,0,4830305001755049440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R1
