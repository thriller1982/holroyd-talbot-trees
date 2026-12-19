module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111111000W : Witness := #[(0,52337168022),(2,454689815731),(12,492973016247)]
def n111111000T : GridCover (Fin System.j7.ncut) Witness := .leaf n111111000W
theorem n111111000V : n111111000T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111111000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111111000B) n111111000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0],#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n111111001V : n111111001T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111111001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111111001B) n111111001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[163985043328973487560,3998326033505823000000,-20729672079986440000000,31094508119979660000000,-10364836039993220000000,0,0,0,0,0,0,0,0,0,0,4421425497796739640000],#[2026079741405386487560,-6366510006487397000000,-10364836039993220000000,51824180199966100000000,-41459344159972880000000,10364836039993220000000,0,0,0,0,0,0,0,0,0,4421425497796739640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n111111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111111010W : Witness := #[(0,52337168022),(2,454689815732),(12,492973016247)]
def n111111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n111111010W
theorem n111111010V : n111111010T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111111010B) n111111010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[580041173835628919202,6433971575579593896960,-31358826427036553000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0],#[580041173835628919202,6433971575579593896960,-31358826427036553000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111111010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111111011W : Witness := #[(0,342232222483),(5,328883888759),(14,287249952474),(15,41633936284)]
def n111111011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111111011W
theorem n111111011V : n111111011T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n111111011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n111111011B) n111111011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[573213465531796334628,3884373667937989000000,-20138876044207372000000,30208314066311058000000,-10069438022103686000000,0,0,0,0,0,0,0,0,0,0,4573260533346158160000],#[1847919692739024334628,-6185064354165697000000,0,30208314066311058000000,-30208314066311058000000,10069438022103686000000,0,0,0,0,0,0,0,0,0,4573260533346158160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111111W : Witness := #[(0,368271314276),(5,315864342862),(14,299868648576),(15,15995694286)]
def n1111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111111W
theorem n1111111V : n1111111T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1111111B) n1111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1124031280585572972292,-5952748985794146000000,9670818585405854000000,0,0,0,0,0,0,0,0,0,0,0,0,4774160774994723840000],#[1613771452540034972292,-5952748985794146000000,0,19341637170811708000000,-9670818585405854000000,0,0,0,0,0,0,0,0,0,0,4774160774994723840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

end HTTrees.Section8.CertJ7R5
