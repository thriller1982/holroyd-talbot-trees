module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1110011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,3072),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011100T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110011100V : n1110011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011100B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110011101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2560,3072),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011101W : Witness := #[(0,273246686020),(4,242251104660),(11,242251104660),(14,234033650963),(15,8217453697)]
def n1110011101T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110011101W
theorem n1110011101V : n1110011101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011101B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110011101B) n1110011101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1153731043250194729560,-4081313309099560000000,0,14834004142750440000000,-7417002071375220000000,0,0,0,0,0,0,0,0,0,0,3726012311597768920000],#[1405324823091243729560,-4081313309099560000000,-7417002071375220000000,37085010356876100000000,-29668008285500880000000,7417002071375220000000,0,0,0,0,0,0,0,0,0,3726012311597768920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110011101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111001111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001111T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n111001111V : n111001111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001111B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,2560),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100W : Witness := #[(1,358290420432),(2,62800759566),(7,289454410001),(8,289454410001)]
def n1110100T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110100W
theorem n1110100V : n1110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110100B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110100B) n1110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,0,0,0,14971651766,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,14971651766,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[81066565802545264726,1362170781471539819480,-6939454815368395000000,8862225671000617000000,0,0,0,0,0,0,0,0,0,0,0,3729724452804624960000],#[81066565802545264726,1362170781471539819480,-6939454815368395000000,8862225671000617000000,0,0,0,0,0,0,0,0,0,0,0,3729724452804624960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101W : Witness := #[(0,214912816032),(4,261695727989),(5,102189761847),(11,261695727989),(14,159505966142)]
def n1110101T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110101W
theorem n1110101V : n1110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110101B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110101B) n1110101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1362540465111586909772,-8371875712090972000000,14650782496108842000000,-4883594165369614000000,0,0,0,0,0,0,0,0,0,0,0,2539468965992199280000],#[1362540465111586909772,-8371875712090972000000,16405632723008857000000,-11522038557639243000000,4883594165369614000000,0,0,0,0,0,0,0,0,0,0,2539468965992199280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,2560),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110110V : n1110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110110B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110111W : Witness := #[(0,214912816032),(4,261695727989),(5,102189761847),(11,261695727989),(14,159505966142)]
def n1110111T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110111W
theorem n1110111V : n1110111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110111B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110111B) n1110111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1362540465111586909772,-8371875712090972000000,14650782496108842000000,-4883594165369614000000,0,0,0,0,0,0,0,0,0,0,0,2539468965992199280000],#[1362540465111586909772,-8371875712090972000000,16405632723008857000000,-11522038557639243000000,4883594165369614000000,0,0,0,0,0,0,0,0,0,0,2539468965992199280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111100000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100000000W : Witness := #[(4,189914385723),(8,143418947611),(10,143418947611),(11,189914385723),(13,143418947611),(14,148988043739),(15,40926341984)]
def n111100000000T : GridCover (Fin System.j2.ncut) Witness := .leaf n111100000000W
theorem n111100000000V : n111100000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100000000B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n111100000000B) n111100000000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,30617000000,0,0,-30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,0,-30617000000,0,14971651766,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14971651766,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[483790991239688138844,-2756264479737078000000,5814608747681091000000,-4391057919005987000000,4391057919005987000000,0,0,0,0,0,0,0,0,0,0,2372014806281620760000],#[1736832803763816138844,-8570873227418169000000,13052768324037286000000,-10205666666687078000000,17564231676023948000000,-8782115838011974000000,0,0,0,0,0,0,0,0,0,2372014806281620760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n111100000000W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n111100000000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ2R1
