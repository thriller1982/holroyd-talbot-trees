module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n0B : GridBox (Fin System.j7.ncut) := fun i => (#[(0,2048),(0,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n0W : Witness := #[(0,280575539568),(12,719424460432)]
def n0T : GridCover (Fin System.j7.ncut) Witness := .leaf n0W
theorem n0V : n0T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n0B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n0B) n0W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[3109673975535740978912,11013309352537968160000,-22026618705046544000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[3109673975535740978912,11013309352537968160000,-22026618705046544000000,0,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n0W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n0W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(0,2048),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100W : Witness := #[(0,43474758961),(2,310209544287),(3,15095082015),(7,157805153685),(8,157805153685),(9,157805153685),(10,157805153685)]
def n100T : GridCover (Fin System.j7.ncut) Witness := .leaf n100W
theorem n100V : n100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n100B) n100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[102860257224985346710,-712886354131275675140,4666165227061434000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[565026383278240346710,-712886354131275675140,-4996875553685856000000,9663040780747290000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n100W 30617000000091851000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(0,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10100W : Witness := #[(0,122807017544),(12,877192982456)]
def n10100T : GridCover (Fin System.j7.ncut) Witness := .leaf n10100W
theorem n10100V : n10100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10100B) n10100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1361059935089274865296,20142763157886615280000,-53714035087710704000000,26857017543855352000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1361059935089274865296,20142763157886615280000,-53714035087710704000000,26857017543855352000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,1024),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010W : Witness := #[(2,72199284004),(4,23799235065),(6,301333826977),(7,277534591912),(9,301333826977),(11,23799235065)]
def n101010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101010W
theorem n101010V : n101010T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n101010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n101010B) n101010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[342470754592999350000,-527303447706551209880,2939186658335573000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[342470754592999350000,-527303447706551209880,3667847838320678000000,-9954598960539914000000,9225937780554809000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101100W : Witness := #[(1,178148658799),(2,55971087025),(3,10915848061),(4,188741101529),(6,188741101529),(9,188741101529),(11,188741101529)]
def n10101100T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101100W
theorem n10101100V : n10101100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10101100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10101100B) n10101100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[327485960725899620220,716083580443895139500,-4065019534068968000000,5778686305513393000000,0,0,0,0,0,0,0,0,0,0,0,1854488345392654220000],#[661696480809536620220,716083580443895139500,-9843705839582361000000,17336058916540179000000,-5778686305513393000000,0,0,0,0,0,0,0,0,0,0,1854488345392654220000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(1024,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011010W : Witness := #[(0,52337168022),(2,454689815731),(12,492973016247)]
def n101011010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101011010W
theorem n101011010V : n101011010T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n101011010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n101011010B) n101011010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0],#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101011010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1010110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,1536),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110110W : Witness := #[(2,126315044530),(3,3750667715),(4,19203062480),(6,283577075092),(7,264374012612),(9,283577075092),(11,19203062480)]
def n1010110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010110110W
theorem n1010110110V : n1010110110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1010110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1010110110B) n1010110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[182167838443848100000,-1004216760774082436600,4455327882325170000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[297002031874003100000,-1004216760774082436600,5043268046275330000000,-17952498780133688000000,26046837924275292000000,-8682279308091764000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010110110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101011011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011100W : Witness := #[(1,112949652062),(2,227233063297),(3,14385778252),(4,129086301278),(8,129086301278),(9,129086301278),(10,129086301278),(11,129086301278)]
def n101011011100T : GridCover (Fin System.j7.ncut) Witness := .leaf n101011011100W
theorem n101011011100V : n101011011100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n101011011100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n101011011100B) n101011011100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[155776330531145297308,761153400181773232660,-4899511159721329000000,7904470572457052000000,0,0,0,0,0,0,0,0,0,0,0,1175781029041966360000],#[596225703272629297308,761153400181773232660,-12803981732178381000000,23713411717371156000000,-7904470572457052000000,0,0,0,0,0,0,0,0,0,0,1175781029041966360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101011011100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101011011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1010110111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111010W : Witness := #[(2,446682584107),(3,577550871),(4,9429328654),(8,9429328654),(9,9429328654),(10,9429328654),(11,9429328654),(12,505593221754)]
def n1010110111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010110111010W
theorem n1010110111010V : n1010110111010T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1010110111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1010110111010B) n1010110111010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[121156450632648036528,8186608235814082014460,-48242910004164853000000,92589788267253790000000,-61630292926369354000000,15479747670442218000000,0,0,0,0,0,0,0,0,0,0],#[138839325650055036528,8186608235814082014460,-48242910004164853000000,91723695001055236000000,-59609408638572728000000,14036258893444628000000,288697755399518000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010110111010W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010110111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10101101110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,1792),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110110W : Witness := #[(2,311397659821),(3,13133699824),(4,33033076416),(7,127575814568),(8,160608890984),(9,160608890984),(10,160608890984),(11,33033076416)]
def n10101101110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101101110110W
theorem n10101101110110V : n10101101110110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10101101110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10101101110110B) n10101101110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[145601924811290765744,-1231018277965042826620,5628073436111101000000,-4917362415257128000000,4917362415257128000000,0,0,0,0,0,0,0,0,0,0,0],#[547716412322698765744,-1231018277965042826620,1722084721482645000000,-15763460946400056000000,39338899322057024000000,-24586812076285640000000,4917362415257128000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101101110110W 30616999999908149000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101101110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R5
