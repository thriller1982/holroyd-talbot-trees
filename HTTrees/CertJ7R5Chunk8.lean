module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10101111111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,1792),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111111110W : Witness := #[(2,8575043601),(5,16391018894),(6,293213057375),(7,214209310887),(9,293213057375),(11,79003746487),(14,86059928062),(15,9334837319)]
def n10101111111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101111111110W
theorem n10101111111110V : n10101111111110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10101111111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10101111111110B) n10101111111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[242507738291943619846,-1630321994771960243220,2681399816124296000000,2920701531670077000000,2920701531670077000000,-2920701531670077000000,0,0,0,0,0,0,0,0,0,1370146345086612080000],#[528312452487766619846,-1630321994771960243220,5100257522316775000000,-29350770239143604000000,65546631192582558000000,-47592022837281808000000,11898005709320452000000,0,0,0,0,0,0,0,0,1370146345086612080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101111111110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101111111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10101111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111111111W : Witness := #[(0,343591205801),(5,328204397099),(14,320451106864),(15,7753290235)]
def n10101111111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101111111111W
theorem n10101111111111V : n10101111111111T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10101111111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10101111111111B) n10101111111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,30617000000,-122468000000,306170000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,30617000000,-122468000000,306170000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[784752402695932753834,-4545810630789300000000,10048634025980083000000,-20097268051960166000000,40194536103920332000000,-20097268051960166000000,0,0,0,0,0,0,0,0,0,5101850800204645760000],#[1022134889820927753834,-4545810630789300000000,10048634025980083000000,-40194536103920332000000,100486340259800830000000,-80389072207840664000000,20097268051960166000000,0,0,0,0,0,0,0,0,5101850800204645760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101111111111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101111111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(0,2048),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110W : Witness := #[(0,122807017544),(12,877192982456)]
def n10110T : GridCover (Fin System.j7.ncut) Witness := .leaf n10110W
theorem n10110V : n10110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10110B) n10110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1361059935089274865296,20142763157886615280000,-53714035087710704000000,26857017543855352000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1361059935089274865296,20142763157886615280000,-53714035087710704000000,26857017543855352000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n101110V : n101110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n101110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n101110B) n101110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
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
def n101111000W : Witness := #[(0,52337168022),(2,454689815731),(12,492973016247)]
def n101111000T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111000W
theorem n101111000V : n101111000T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n101111000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n101111000B) n101111000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0],#[580041173835628919202,6433971575591462883180,-31358826427067170000000,45280064515303197000000,-15093354838434399000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n1011110010V : n1011110010T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1011110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1011110010B) n1011110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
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

def n1011110011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011000W : Witness := #[(0,10795721580),(2,459141186352),(12,530063092069)]
def n1011110011000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011110011000W
theorem n1011110011000V : n1011110011000T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n1011110011000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n1011110011000B) n1011110011000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27249130000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[119620346073199566854,8663685082528949900560,-50858241056967108000000,97373650139259438000000,-64915766759506292000000,16228941689876573000000,0,0,0,0,0,0,0,0,0,0],#[119620346073199566854,8663685082528949900560,-50858241056967108000000,97373650139259438000000,-64915766759506292000000,16228941689876573000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011110011000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011110011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,1792),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110010W : Witness := #[(0,35549162093),(2,338646338278),(3,11737314946),(7,153516796171),(8,153516796171),(9,153516796171),(10,153516796171)]
def n10111100110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111100110010W
theorem n10111100110010V : n10111100110010T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10111100110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10111100110010B) n10111100110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[99318222637223946986,-924598282229340299160,5668111190690019000000,-4700223748367507000000,4700223748367507000000,0,0,0,0,0,0,0,0,0,0,0],#[458679594338905946986,-924598282229340299160,967887442322512000000,-14100671245102521000000,37601789986940056000000,-23501118741837535000000,4700223748367507000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111100110010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111100110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111001100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100110W : Witness := #[(0,43905776908),(2,328332747844),(3,15703178520),(7,153014574182),(8,153014574182),(9,153014574182),(10,153014574182)]
def n101111001100110T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111001100110W
theorem n101111001100110V : n101111001100110T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n101111001100110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n101111001100110B) n101111001100110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[92370840689545171412,-1071726007547445049680,5367716523009454000000,0,-4684847217730294000000,4684847217730294000000,0,0,0,0,0,0,0,0,0,0],#[573155057436385171412,-1071726007547445049680,-4001977912451134000000,9369694435460588000000,-4684847217730294000000,9369694435460588000000,-4684847217730294000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111001100110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111001100110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100110011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011100W : Witness := #[(0,8481430460),(2,329503408314),(7,145263159836),(8,161455664212),(9,161455664212),(10,161455664212),(11,16192504376),(15,16192504376)]
def n10111100110011100T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111100110011100W
theorem n10111100110011100V : n10111100110011100T.valid (certificateCheck System.j7 4 atomColumns) (orderRequired System.j7) n10111100110011100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 4 n10111100110011100B) n10111100110011100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,214319000000,-122468000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[93991818106607522408,-1203784455493760753080,6136649594130918000000,-6430585790618780000000,7917883510058756000000,-1487297719439976000000,0,0,0,0,0,0,0,0,0,0],#[589757724586599522408,-1203784455493760753080,201829709992130000000,-17294322752315256000000,58823690947665656000000,-56359232408886812000000,25707972168854004000000,-4943288071178804000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111100110011100W 30616999999938766000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111100110011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R5
