module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111000101000000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3472),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000000W : Witness := #[(4,97373241426),(5,154638858047),(7,319964125065),(8,165325267018),(9,262698508444)]
def n111000101000000T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101000000W
theorem n111000101000000V : n111000101000000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101000000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101000000B) n111000101000000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-153085000000,153085000000,-183702000000,122468000000,-30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101000000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[17733297420165262000,3439017588993945280000,-14530919533940104000000,-1753301384085157000000,65067788551635421000000,-73110828784665369000000,51962984618315367000000,-48654522302110418000000,34123602768170314000000,-9796341617115105000000,0,0,0,0,0,4182380921175572960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101000000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101000000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000101000001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3472,3488),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000001W : Witness := #[(4,98318204157),(5,149749746116),(7,317704445934),(8,167954699818),(9,266272903975)]
def n111000101000001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101000001W
theorem n111000101000001V : n111000101000001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101000001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101000001B) n111000101000001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-122468000000,367404000000,-581723000000,459255000000,-183702000000,30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101000001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[23662966313564059000,3320017996739890840000,-14312044997994850000000,6577797980843872000000,6298718080634812000000,97829730012030900000000,-208675126669183021000000,171480328688339149000000,-63784291071504434000000,8152477501002575000000,0,0,0,0,0,4239288300521339000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101000001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101000001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000101000000T n111000101000001T
theorem n11100010100000V : n11100010100000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010100000B := by
  change _ ∧ n111000101000000T.valid _ _ (n11100010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101000001T.valid _ _ (n11100010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000101000000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000000V,n111000101000001V⟩

def n11100010100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(2080,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100001W : Witness := #[(4,115797983909),(5,66940129551),(7,278448053911),(8,211507924360),(9,327305908269)]
def n11100010100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010100001W
theorem n11100010100001V : n11100010100001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010100001B) n11100010100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,673574000000,-1010361000000,979744000000,-612340000000,214319000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[104783105682806883000,11365201574773216240000,-80722624967359865000000,211939505789790319000000,-296596148518202761000000,314200261670973016000000,-230097243962144655000000,97773113100546039000000,-18546369060065060000000,0,0,0,0,0,0,5210984996605425960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010100001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100010100000T n11100010100001T
theorem n1110001010000V : n1110001010000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010000B := by
  change _ ∧ n11100010100000T.valid _ _ (n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010100001T.valid _ _ (n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100010100000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100000V,n11100010100001V⟩

def n111000101000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3504),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100W : Witness := #[(4,98513204060),(5,149842276371),(7,317605289417),(8,167763013046),(9,266276217106)]
def n111000101000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101000100W
theorem n111000101000100V : n111000101000100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101000100B) n111000101000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,91851000000,153085000000,-459255000000,428638000000,-183702000000,30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,214319000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[20762093587647220000,3327990848204869040000,-14311842121731196000000,6581036732188515000000,4714626620837661000000,105688658304342259000000,-224371427813843335000000,187173391081654820000000,-71633705986045518000000,9724121146080289000000,0,0,0,0,0,4239341048349889040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101000100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101000100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000101000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3504,3520),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101W : Witness := #[(4,100923311856),(5,145173584029),(7,314442320105),(8,169268736076),(9,270192047933)]
def n111000101000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101000101W
theorem n111000101000101V : n111000101000101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101000101B) n111000101000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,30617000000,-153085000000,122468000000,-30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[6673873122131672000,3254872900641889960000,-14072060136870678000000,-2709621166180248000000,70100584768763743000000,-79727865283418528000000,51226371612399694000000,-40624628387600306000000,27907378833819752000000,-8272469931564661000000,0,0,0,0,0,4301684364413623720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101000101W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000101000100T n111000101000101T
theorem n11100010100010V : n11100010100010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010100010B := by
  change _ ∧ n111000101000100T.valid _ _ (n11100010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101000101T.valid _ _ (n11100010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000101000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100V,n111000101000101V⟩

def n11100010100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(2080,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011W : Witness := #[(4,117290397557),(7,255139734962),(8,255139734962),(9,372430132519)]
def n11100010100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010100011W
theorem n11100010100011V : n11100010100011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010100011B) n11100010100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,704191000000,-1163446000000,1285914000000,-918510000000,367404000000,-61234000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[335901884479917859000,10809893360618446000000,-87630466836671115000000,246638720918024021000000,-362997828570716488000000,392985375509390272000000,-287399508162705812000000,121209093877347568000000,-22805386734668446000000,0,0,0,0,0,0,5929400551013795960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010100011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100010100010T n11100010100011T
theorem n1110001010001V : n1110001010001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010001B := by
  change _ ∧ n11100010100010T.valid _ _ (n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010100011T.valid _ _ (n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100010100010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100010100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010V,n11100010100011V⟩

def n111000101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110001010000T n1110001010001T
theorem n111000101000V : n111000101000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101000B := by
  change _ ∧ n1110001010000T.valid _ _ (n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001010001T.valid _ _ (n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110001010000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010000V,n1110001010001V⟩

def n111000101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(2112,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101001W : Witness := #[(0,261920585228),(4,296128932504),(5,72910774882),(7,72910774882),(9,296128932504)]
def n111000101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101001W
theorem n111000101001V : n111000101001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101001B) n111000101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,489872000000,-551106000000,367404000000,-153085000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[132757391397803360000,8394486687359103680000,-58864095547974196000000,140600654034475100000000,-143107648725489678000000,86475862372077676000000,-34171351659563870000000,6834270331912774000000,0,0,0,0,0,0,0,4714621353766983360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000101000T n111000101001T
theorem n11100010100V : n11100010100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010100B := by
  change _ ∧ n111000101000T.valid _ _ (n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101001T.valid _ _ (n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000101000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000V,n111000101001V⟩

end HTTrees.Section8.CertJ5R6
