module

public import HTTrees.Section8ReplaySelectedBool

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n110111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110111100W : Witness := #[(0,33525848600),(2,485070328508),(12,481403822891)]
def n110111100T : GridCover (Fin System.j7.ncut) Witness := .leaf n110111100W
theorem n110111100V : n110111100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n110111100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n110111100B) n110111100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0],#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110111100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101111010W : Witness := #[(0,215439985158),(2,105128464939),(5,114602912032),(7,169857887476),(8,55254975444),(9,55254975444),(10,169857887476),(16,114602912032)]
def n1101111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101111010W
theorem n1101111010V : n1101111010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1101111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1101111010B) n1101111010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[13946049458702386616,2306709374051558059420,-8999415445182817000000,10526392073051232000000,-3508797357683744000000,0,0,0,0,0,0,0,0,0,0,1824574625995546880000],#[13946049458702386616,2306709374051558059420,-15766381777858609000000,32894975228285100000000,-20802155763410768000000,5200538940852692000000,0,0,0,0,0,0,0,0,0,1824574625995546880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101111010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101111011W : Witness := #[(0,341580585961),(5,199061156964),(7,130148550055),(10,130148550055),(14,68912606909),(16,130148550055)]
def n1101111011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101111011W
theorem n1101111011V : n1101111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1101111011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1101111011B) n1101111011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[527627089460127710424,2881929481310907750000,-10079413599800723000000,6094655442766788000000,0,0,0,0,0,0,0,0,0,0,0,3169220830238729760000],#[527627089460127710424,-1337865090154798250000,-1639824456869311000000,9844377185368952000000,-3984758157033935000000,0,0,0,0,0,0,0,0,0,0,3169220830238729760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101111011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n110111110W : Witness := #[(0,33525848600),(2,485070328508),(12,481403822891)]
def n110111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n110111110W
theorem n110111110V : n110111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n110111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n110111110B) n110111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0],#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110111110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n110111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110111111W : Witness := #[(0,336144703802),(5,331927648099),(14,261487338984),(15,70440309115)]
def n110111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n110111111W
theorem n110111111V : n110111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n110111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n110111111B) n110111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,91851000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,91851000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[621181844447048863834,2782624552894166000000,-20325257603694166000000,30487886405541249000000,-10162628801847083000000,0,0,0,0,0,0,0,0,0,0,4163098085990026560000],#[2777852788621003863834,-17542633050800000000000,30487886405541249000000,0,-20325257603694166000000,10162628801847083000000,0,0,0,0,0,0,0,0,0,4163098085990026560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100W : Witness := #[(0,94295875423),(2,301901374859),(12,603802749718)]
def n11100T : GridCover (Fin System.j7.ncut) Witness := .leaf n11100W
theorem n11100V : n11100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n11100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n11100B) n11100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1045077594795432509988,9243314394072088657020,-27729943182174009000000,18486628788116006000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1045077594795432509988,9243314394072088657020,-27729943182174009000000,18486628788116006000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n111010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010000W : Witness := #[(0,33525848600),(2,485070328508),(12,481403822891)]
def n111010000T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010000W
theorem n111010000V : n111010000T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111010000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111010000B) n111010000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0],#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100010W : Witness := #[(1,161616323574),(2,104265482066),(3,13136033548),(4,180245540203),(6,180245540203),(9,180245540203),(11,180245540203)]
def n1110100010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110100010W
theorem n1110100010V : n1110100010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1110100010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1110100010B) n1110100010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[180159802412968169720,40827235579304954480,-2326281439980529000000,5518577704395251000000,0,0,0,0,0,0,0,0,0,0,0,1682390372814153720000],#[582345741552084169720,40827235579304954480,-7844859144375780000000,11037155408790502000000,5518577704395251000000,-5518577704395251000000,0,0,0,0,0,0,0,0,0,1682390372814153720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110100010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110100010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110100011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100011W : Witness := #[(1,88195462386),(2,109567492159),(4,146500630614),(6,146500630614),(9,146500630614),(10,72078174333),(11,218578804947),(16,72078174333)]
def n1110100011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110100011W
theorem n1110100011V : n1110100011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1110100011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1110100011B) n1110100011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-91851000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[426853119114541282158,2020936611933655681020,-14371686681397501000000,19933132052383065000000,-4413634927106922000000,0,0,0,0,0,0,0,0,0,0,2065640441484334800000],#[426853119114541282158,2020936611933655681020,-23342506296415177000000,51115676063739183000000,-28832176786998825000000,4413634927106922000000,0,0,0,0,0,0,0,0,0,2065640441484334800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110100011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111010010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010010W : Witness := #[(0,33525848600),(2,485070328508),(12,481403822891)]
def n111010010T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010010W
theorem n111010010V : n111010010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111010010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111010010B) n111010010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0],#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R2
