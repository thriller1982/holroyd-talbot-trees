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

def n1101111010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(3072,3584),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101111010100W : Witness := #[(0,10795721580),(2,459141186352),(12,530063092069)]
def n1101111010100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101111010100W
theorem n1101111010100V : n1101111010100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1101111010100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1101111010100B) n1101111010100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[119620346073199566854,8663685082528949900560,-50858241056967108000000,97373650139259438000000,-64915766759506292000000,16228941689876573000000,0,0,0,0,0,0,0,0,0,0],#[119620346073199566854,8663685082528949900560,-50858241056967108000000,97373650139259438000000,-64915766759506292000000,16228941689876573000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101111010100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101111010100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101111010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(3072,3584),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101111010101W : Witness := #[(0,326470402508),(5,244863805763),(7,91900992983),(10,91900992983),(14,132918997843),(15,20043814937),(16,91900992983)]
def n1101111010101T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101111010101W
theorem n1101111010101V : n1101111010101T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1101111010101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1101111010101B) n1101111010101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,122468000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,122468000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[128997860410232150458,3749677332635418790000,-10310727843206282000000,0,14993990282091542000000,-7496995141045771000000,0,0,0,0,0,0,0,0,0,3579323102742213840000],#[742679342336361150458,-933585106249841210000,-10310727843206282000000,24360515159862062000000,944202965435762000000,-17807722984252053000000,7496995141045771000000,0,0,0,0,0,0,0,0,3579323102742213840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101111010101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101111010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n110111101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110111101011W : Witness := #[(0,322935882681),(5,338532058660),(14,277713079071),(15,60818979589)]
def n110111101011T : GridCover (Fin System.j7.ncut) Witness := .leaf n110111101011W
theorem n110111101011V : n110111101011T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n110111101011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n110111101011B) n110111101011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[163985043328973487560,3998326033505823000000,-20729672079986440000000,31094508119979660000000,-10364836039993220000000,0,0,0,0,0,0,0,0,0,0,4421425497796739640000],#[2026079741405386487560,-6366510006487397000000,-10364836039993220000000,51824180199966100000000,-41459344159972880000000,10364836039993220000000,0,0,0,0,0,0,0,0,0,4421425497796739640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110111101011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110111101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101111011W : Witness := #[(0,342165574943),(5,197906083114),(7,131011129415),(10,131011129415),(14,66894953699),(16,131011129415)]
def n1101111011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101111011W
theorem n1101111011V : n1101111011T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1101111011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1101111011B) n1101111011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[350930304347788629324,2989160044546327950000,-10070458296000393000000,6059290546701338000000,0,0,0,0,0,0,0,0,0,0,0,3150831084284695760000],#[350930304347788629324,-1107085550258238050000,-1877967106391261000000,9985380450494882000000,-4011167749299055000000,0,0,0,0,0,0,0,0,0,0,3150831084284695760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101111011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n110111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110111110W : Witness := #[(0,52337168022),(2,454689815731),(12,492973016247)]
def n110111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n110111110W
theorem n110111110V : n110111110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n110111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n110111110B) n110111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0],#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110111110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11011111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(1024,1536),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011111100W : Witness := #[(0,241747587254),(2,95673289371),(5,115805534606),(7,165644780844),(8,49839246237),(9,49839246237),(10,165644780844),(16,115805534606)]
def n11011111100T : GridCover (Fin System.j7.ncut) Witness := .leaf n11011111100W
theorem n11011111100V : n11011111100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n11011111100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n11011111100B) n11011111100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[174243565772968995738,1766822065217476252380,-4162007005391897000000,493761648894210000000,1525928202068846000000,0,0,0,0,0,0,0,0,0,0,1843721387576589040000],#[174243565772968995738,1766822065217476252380,-10265719813544813000000,16740566967187388000000,-5071546254978280000000,-30617000000,0,0,0,0,0,0,0,0,0,1843721387576589040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11011111100W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11011111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11011111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(1536,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011111101W : Witness := #[(0,330196057124),(5,334901971438),(14,281301291408),(15,53600680030)]
def n11011111101T : GridCover (Fin System.j7.ncut) Witness := .leaf n11011111101W
theorem n11011111101V : n11011111101T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n11011111101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n11011111101B) n11011111101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[317955680392652781508,3955451889434492000000,-20507387319034492000000,30761080978551738000000,-10253693659517246000000,0,0,0,0,0,0,0,0,0,0,4478552852300142720000],#[1959047700871162781508,-6298241770082754000000,-10253693659517246000000,61522161957103476000000,-61522161957103476000000,20507387319034492000000,0,0,0,0,0,0,0,0,0,4478552852300142720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11011111101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11011111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101111111W : Witness := #[(0,331849840410),(5,334075079795),(14,254346814867),(15,79728264928)]
def n1101111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101111111W
theorem n1101111111V : n1101111111T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1101111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1101111111B) n1101111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,122468000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,122468000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[197034033781950772970,2557094179517030000000,-10228376718083515000000,10228376718083515000000,0,0,0,0,0,0,0,0,0,0,0,4049414944007128280000],#[2638074321082526772970,-17899659256650000000000,40913506872334060000000,-30685130154250545000000,10228376718083515000000,0,0,0,0,0,0,0,0,0,0,4049414944007128280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100W : Witness := #[(0,122807017544),(12,877192982456)]
def n11100T : GridCover (Fin System.j7.ncut) Witness := .leaf n11100W
theorem n11100V : n11100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n11100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n11100B) n11100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1361059935089274865296,20142763157886615280000,-53714035087710704000000,26857017543855352000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1361059935089274865296,20142763157886615280000,-53714035087710704000000,26857017543855352000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11101000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101000W : Witness := #[(1,162630019882),(2,111936842851),(3,18978831939),(4,176613576332),(6,176613576332),(9,176613576332),(11,176613576332)]
def n11101000T : GridCover (Fin System.j7.ncut) Witness := .leaf n11101000W
theorem n11101000V : n11101000T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n11101000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n11101000B) n11101000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[134732716413314993960,-161534922504205533220,-1980207548987777000000,5407377866556844000000,0,0,0,0,0,0,0,0,0,0,0,1692942728367245960000],#[715807613889677993960,-161534922504205533220,-12794963282101465000000,27036889332784220000000,-10814755733113688000000,0,0,0,0,0,0,0,0,0,0,1692942728367245960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11101000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11101000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R5
