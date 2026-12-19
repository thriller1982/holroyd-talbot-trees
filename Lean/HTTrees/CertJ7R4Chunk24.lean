module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101010W : Witness := #[(1,162084980308),(2,110197658056),(3,18916822490),(4,177200134786),(6,177200134786),(9,177200134786),(11,177200134786)]
def n11101010T : GridCover (Fin System.j7.ncut) Witness := .leaf n11101010W
theorem n11101010V : n11101010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n11101010B) n11101010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[96945794132548564240,-88860846305543768320,-2051414830042410000000,5425336526742962000000,0,0,0,0,0,0,0,0,0,0,0,1687268986310612240000],#[676122148308878564240,-88860846305543768320,-12902087883528334000000,27126682633714810000000,-10850673053485924000000,0,0,0,0,0,0,0,0,0,0,1687268986310612240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11101010W 30616999999938766000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111010110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010110W : Witness := #[(0,47642301550),(2,456942418555),(12,495415279895)]
def n111010110T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010110W
theorem n111010110V : n111010110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n111010110B) n111010110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26942960000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[528006157194149609570,6465846453880671887900,-31514182844737210000000,45504388873635645000000,-15168129624545215000000,0,0,0,0,0,0,0,0,0,0,0],#[528006157194149609570,6465846453880671887900,-31514182844737210000000,45504388873635645000000,-15168129624545215000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101110000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110000W : Witness := #[(2,455925951730),(4,4493296584),(6,4810517451),(9,4810517451),(11,4810517451),(12,524831978467),(15,317220866)]
def n1110101110000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101110000W
theorem n1110101110000V : n1110101110000T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110101110000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1110101110000B) n1110101110000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[63250623309598923078,8617810120049050929400,-50610605100373680000000,96873959649245279000000,-64432118702948145000000,16068780684724139000000,0,0,0,0,0,0,0,0,0,0],#[72962974563920923078,8617810120049050929400,-50777313415679591000000,97217088631111423000000,-64618251720762700000000,16078493035978461000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101110000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110001W : Witness := #[(1,65798654970),(6,233550336258),(9,233550336258),(11,233550336258),(14,197577295528),(15,35973040729)]
def n1110101110001T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101110001W
theorem n1110101110001V : n1110101110001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110101110001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1110101110001B) n1110101110001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[],#[],#[],#[],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[328814038626021125462,-191109794759797340000,-7150610645241803000000,14301221290452989000000,7150610645149952000000,-7150610645180569000000,0,0,0,0,0,0,0,0,0,3830546032267610120000],#[1430200626625814125462,-191109794759797340000,-28602442580814127000000,57204885161597637000000,-7150610645241803000000,-21451831935541707000000,7150610645180569000000,0,0,0,0,0,0,0,0,3830546032267610120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101110001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110010W : Witness := #[(0,5524373323),(2,461587893412),(12,532887733265)]
def n1110101110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101110010W
theorem n1110101110010V : n1110101110010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110101110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1110101110010B) n1110101110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[61195954319506592990,8709852797593416617360,-51129258384902816000000,97892542376247030000000,-65261694917498020000000,16315423729374505000000,0,0,0,0,0,0,0,0,0,0],#[61195954319506592990,8709852797593416617360,-51129258384902816000000,97892542376247030000000,-65261694917498020000000,16315423729374505000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101110010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110011W : Witness := #[(0,342023655239),(5,328988172380),(14,308222165949),(15,20766006431)]
def n1110101110011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101110011W
theorem n1110101110011V : n1110101110011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110101110011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1110101110011B) n1110101110011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[787896497595100889080,-5133260828760923000000,10072630873758460000000,-10072630873758460000000,20145261747516920000000,-10072630873758460000000,0,0,0,0,0,0,0,0,0,4907155788527477160000],#[1423689316493027889080,-5133260828760923000000,0,0,40290523495033840000000,-40290523495033840000000,10072630873758460000000,0,0,0,0,0,0,0,0,4907155788527477160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101110011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111010111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3584,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111010W : Witness := #[(1,27569064656),(5,17546055023),(6,234334706324),(9,234334706324),(11,234334706324),(14,225479280071),(15,26401481277)]
def n111010111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010111010W
theorem n111010111010V : n111010111010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n111010111010B) n111010111010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[686797287671493806248,-544278949499080520000,-14349251407043816000000,36947543650949156000000,-14886458973713624000000,0,0,0,0,0,0,0,0,0,0,3876807439200315320000],#[1495131439929402806248,-544278949499080520000,-29235710380757440000000,66720461598376404000000,-29772917947427248000000,0,0,0,0,0,0,0,0,0,0,3876807439200315320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010111010W 30616999999969383000000 122468000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111010111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111011W : Witness := #[(0,358645054102),(5,320677472949),(14,314717611128),(15,5959861821)]
def n111010111011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010111011W
theorem n111010111011V : n111010111011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010111011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n111010111011B) n111010111011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1128193651341835038934,-5062937254320467000000,0,19636364378559066000000,-9818182189279533000000,0,0,0,0,0,0,0,0,0,0,5010568731951107520000],#[1310666740715392038934,-5062937254320467000000,0,9818182189279533000000,9818182189279533000000,-9818182189279533000000,0,0,0,0,0,0,0,0,0,5010568731951107520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101111W : Witness := #[(0,295273824508),(2,46118765365),(5,329303705063),(14,287715175821),(15,41588529242)]
def n1110101111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101111W
theorem n1110101111V : n1110101111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110101111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1110101111B) n1110101111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-183702000000,398021000000,-275553000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-183702000000,398021000000,-275553000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[150023279140001634258,4797977115487965729700,-28834856374561408000000,50411457689569355000000,-20164583075827742000000,0,0,0,0,0,0,0,0,0,0,4580667279818009640000],#[1423339278942315634258,4797977115487965729700,-59081730988303021000000,131069789992880323000000,-90740623841224839000000,20164583075827742000000,0,0,0,0,0,0,0,0,0,4580667279818009640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011000W : Witness := #[(0,47642301550),(2,456942418555),(12,495415279895)]
def n111011000T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011000W
theorem n111011000V : n111011000T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111011000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n111011000B) n111011000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26942960000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[528006157194149609570,6465846453880671887900,-31514182844737210000000,45504388873635645000000,-15168129624545215000000,0,0,0,0,0,0,0,0,0,0,0],#[528006157194149609570,6465846453880671887900,-31514182844737210000000,45504388873635645000000,-15168129624545215000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R4
