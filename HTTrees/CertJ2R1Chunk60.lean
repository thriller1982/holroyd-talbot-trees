module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1110001110111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2816,3072),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110111W : Witness := #[(0,253736737233),(4,248754420922),(5,26719757029),(11,248754420922),(14,222034663894)]
def n1110001110111T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110001110111W
theorem n1110001110111V : n1110001110111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110111B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110001110111B) n1110001110111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1184520660939613453804,-3464959793605359000000,-6798035304442598000000,33990176522212990000000,-27192141217770392000000,6798035304442598000000,0,0,0,0,0,0,0,0,0,3534978358310150960000],#[1184520660939613453804,-3464959793605359000000,-7616114105368874000000,40788211826655588000000,-45950089529245634000000,26374062416844116000000,-6798035304442598000000,0,0,0,0,0,0,0,0,3534978358310150960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110001110111W 30617000000000000000000 122468000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110001110111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001111W : Witness := #[(0,273246686020),(4,242251104660),(11,242251104660),(14,234033650963),(15,8217453697)]
def n1110001111T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110001111W
theorem n1110001111V : n1110001111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001111B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110001111B) n1110001111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1153731043250194729560,-4081313309099560000000,0,14834004142750440000000,-7417002071375220000000,0,0,0,0,0,0,0,0,0,0,3726012311597768920000],#[1405324823091243729560,-4081313309099560000000,-7417002071375220000000,37085010356876100000000,-29668008285500880000000,7417002071375220000000,0,0,0,0,0,0,0,0,0,3726012311597768920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110001111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110001111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,2560),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110010T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110010V : n1110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110010B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110011000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011000T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110011000V : n1110011000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011000B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110011001000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001000T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110011001000V : n1110011001000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001000B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110011001001000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3008),(2048,2176),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001000T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110011001001000V : n1110011001001000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001000B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110011001001001000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3040),(2048,2112),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001001000T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110011001001001000V : n1110011001001001000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001001000B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110011001001001001000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3056),(2048,2080),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001001001000T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110011001001001001000V : n1110011001001001001000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001001001000B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

end HTTrees.Section8.CertJ2R1
