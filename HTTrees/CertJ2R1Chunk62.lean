module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11100110010010010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2080,2112),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010010010011W : Witness := #[(0,261844673592),(4,246051775469),(11,246051775469),(14,213867243347),(15,32184532122)]
def n11100110010010010011T : GridCover (Fin System.j2.ncut) Witness := .leaf n11100110010010010011W
theorem n11100110010010010011V : n11100110010010010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010010010011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11100110010010010011B) n11100110010010010011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-30617000000,0,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,30616938766,-30617000000,61234000000,-30617000000,0,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[864046549480487109254,-4856903413550637000000,7533367209534373000000,0,0,-7533367209534373000000,15066734419068746000000,-7533367209534373000000,0,0,0,0,0,0,0,3404946162568651480000],#[1849440369459761109254,-4856903413550637000000,-30133468838137492000000,150667344190687460000000,-263667852333703055000000,256134485124168682000000,-135600609771618714000000,30133468838137492000000,0,0,0,0,0,0,0,3404946162568651480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11100110010010010011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11100110010010010011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111001100100100101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2048,2112),(3136,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100100101T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n111001100100100101V : n111001100100100101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100100101B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n11100110010010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2112,2176),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010010011W : Witness := #[(0,259927909408),(4,246690696864),(11,246690696864),(14,216976799514),(15,29713897350)]
def n11100110010010011T : GridCover (Fin System.j2.ncut) Witness := .leaf n11100110010010011W
theorem n11100110010010011V : n11100110010010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010010011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11100110010010011B) n11100110010010011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-30617000000,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,61234000000,-30617000000,-30617000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[851857113130212821824,-4662301892529824000000,7552929065885088000000,0,-7552929065885088000000,15105858131770176000000,-7552929065885088000000,0,0,0,0,0,0,0,0,3454452908774471760000],#[1761607508295162821824,-4662301892529824000000,-22658787197655264000000,105741006922391232000000,-158611510383586848000000,135952723185931584000000,-67976361592965792000000,15105858131770176000000,0,0,0,0,0,0,0,3454452908774471760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11100110010010011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11100110010010011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111001100100101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(3200,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100101T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n111001100100101V : n111001100100101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100101B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n11100110010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2176,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010011W : Witness := #[(0,256381631359),(4,247872789547),(11,247872789547),(14,222577726150),(15,25295063397)]
def n11100110010011T : GridCover (Fin System.j2.ncut) Witness := .leaf n11100110010011W
theorem n11100110010011V : n11100110010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11100110010011B) n11100110010011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[828450174040438395002,-4309871297379002000000,7589121197560499000000,-7589121197560499000000,15178242395120998000000,-7589121197560499000000,0,0,0,0,0,0,0,0,0,3543624365597966000000],#[1602909130066387395002,-4309871297379002000000,-15178242395120998000000,60712969580483992000000,-53123848382923493000000,15178242395120998000000,0,0,0,0,0,0,0,0,0,3543624365597966000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11100110010011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11100110010011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111001100101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(3328,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100101T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n111001100101V : n111001100101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100101B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n11100110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2304,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110011W : Witness := #[(0,257826467548),(4,247391177484),(11,247391177484),(14,230692580663),(15,16698596821)]
def n11100110011T : GridCover (Fin System.j2.ncut) Witness := .leaf n11100110011W
theorem n11100110011V : n11100110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11100110011B) n11100110011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[896385544394824896744,-3933619604794744000000,0,15148751362055256000000,-7574375681027628000000,0,0,0,0,0,0,0,0,0,0,3672819665922716920000],#[1407646483263381896744,-3933619604794744000000,-15148751362055256000000,60595005448221024000000,-53020629767193396000000,15148751362055256000000,0,0,0,0,0,0,0,0,0,3672819665922716920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11100110011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11100110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111001101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,2560),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001101T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n111001101V : n111001101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001101B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

end HTTrees.Section8.CertJ2R1
