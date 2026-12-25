module

public import HTTrees.Section8ReplaySelectedBool

public import HTTrees.Section8ReplayMomentsFast

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1010111111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111110W : Witness := #[(0,223496708),(2,479529749391),(12,520246753901)]
def n1010111111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010111111110W
theorem n1010111111110V : n1010111111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010111111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1010111111110B) n1010111111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[2445236342870258166,8159328745531949397980,-49031817119643421000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0],#[2445236342870258166,8159328745531949397980,-49031817119643421000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010111111110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010111111110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1010111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111111W : Witness := #[(0,295864466922),(5,283891089777),(6,45451117841),(7,45451117841),(9,45451117841),(14,276750543031),(15,7140546746)]
def n1010111111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010111111111W
theorem n1010111111111V : n1010111111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010111111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1010111111111B) n1010111111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[835390031312843843182,-3648449121665082570000,0,8691893495702409000000,8691893495702409000000,-8691893495702409000000,0,0,0,0,0,0,0,0,0,4406101115509666040000],#[1054012151035125843182,-3648449121665082570000,-1391576874937897000000,1391576874937897000000,34767573982809636000000,-34767573982809636000000,8691893495702409000000,0,0,0,0,0,0,0,0,4406101115509666040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010111111111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010111111111W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(0,2048),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110W : Witness := #[(0,107142857143),(12,892857142857)]
def n10110T : GridCover (Fin System.j7.ncut) Witness := .leaf n10110W
theorem n10110V : n10110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n10110B) n10110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1187447541073011916462,20502455357134678030000,-54673214285705538000000,27336607142852769000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1187447541073011916462,20502455357134678030000,-54673214285705538000000,27336607142852769000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,1024),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110W : Witness := #[(0,29203539661),(2,93356374570),(3,14408623),(6,292475225715),(7,292475225715),(9,292475225715)]
def n101110T : GridCover (Fin System.j7.ncut) Witness := .leaf n101110W
theorem n101110V : n101110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101110B) n101110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[323311426091382374000,-300774639835255975400,2858292120209690000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[323752574901773374000,-300774639835255975400,2858292120209690000000,-8954713985716155000000,8954713985716155000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(1024,2048),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000W : Witness := #[(0,42933999455),(2,469896949918),(12,487169050627)]
def n101111000T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111000W
theorem n101111000V : n101111000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101111000B) n101111000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0],#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111000W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,1536),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110010W : Witness := #[(0,16013920721),(2,133317686995),(3,1476640539),(6,283063917248),(7,283063917248),(9,283063917248)]
def n1011110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011110010W
theorem n1011110010V : n1011110010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1011110010B) n1011110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[140415503505076574000,-425996089208202168900,4081787622725915000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[185625806887639574000,-425996089208202168900,4081787622725915000000,-17333135908764032000000,25999703863146048000000,-8666567954382016000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011110010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011000W : Witness := #[(0,34787073975),(2,373605738634),(3,14185999070),(7,114481996195),(8,114481996195),(9,114481996195),(10,114481996195),(12,119493203541)]
def n1011110011000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011110011000W
theorem n1011110011000V : n1011110011000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1011110011000B) n1011110011000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[29390286760255715776,732951053123444816520,-6700502029004325000000,18446045199386467000000,-11128998373756873000000,3658523412814797000000,0,0,0,0,0,0,0,0,0,0],#[463723020286445715776,732951053123444816520,-10205597306506640000000,11435854644381837000000,13406668568759332000000,-13866952974696778000000,3505095277502315000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011110011000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011110011000W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,1792),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110010W : Witness := #[(0,21276049150),(2,161373248897),(3,6288985737),(6,270353905405),(7,270353905405),(9,270353905405)]
def n10111100110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111100110010W
theorem n10111100110010V : n10111100110010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n10111100110010B) n10111100110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[77919085876871320000,-994034815121545049340,4940764761479449000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[270468962186600320000,-994034815121545049340,4940764761479449000000,-24832276565354655000000,49664553130709310000000,-33109702087139540000000,8277425521784885000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111100110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111100110010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100110011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011000W : Witness := #[(0,35750462649),(2,336202770186),(3,12034172017),(7,154003148787),(8,154003148787),(9,154003148787),(10,154003148787)]
def n10111100110011000T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111100110011000W
theorem n10111100110011000V : n10111100110011000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110011000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n10111100110011000B) n10111100110011000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[94096402365350942842,-982808427809820106920,5578405808373183000000,0,-4715114406411579000000,4715114406411579000000,0,0,0,0,0,0,0,0,0,0],#[462546647009839942842,-982808427809820106920,863291401961604000000,-14145343219234737000000,42436029657704211000000,-37720915251292632000000,18860457625646316000000,-4715114406411579000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111100110011000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111100110011000W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111001100110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100110010W : Witness := #[(0,27290216733),(2,321836847034),(5,14773848236),(7,155331309940),(8,155331309940),(9,155331309940),(10,155331309940),(15,14773848236)]
def n101111001100110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111001100110010W
theorem n101111001100110010V : n101111001100110010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101111001100110010B) n101111001100110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,91851000000,-61234000000,61234000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[94384497306165212816,-970225096393974271480,5550230940648610000000,-452330911441612000000,-4303447804991368000000,5208109627874592000000,-452330911441612000000,0,0,0,0,0,0,0,0,0],#[546715408747777212816,-1422556007835586271480,1699114047098854000000,-15171997972182164000000,43706670270780044000000,-38046229731463840000000,18118453042848696000000,-4303447804991368000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111001100110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111001100110010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R3
