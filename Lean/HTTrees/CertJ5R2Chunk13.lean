module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n110B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110W : Witness := #[(0,10894064597),(2,374131095049),(5,307487420177),(7,307487420177)]
def n110T : GridCover (Fin System.j5.ncut) Witness := .leaf n110W
theorem n110V : n110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n110B) n110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-25000000000,80617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[120742774427418338000,1486437271090433760220,-7373912950003185000000,9414342343559209000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000000W : Witness := #[(0,4002581030),(2,396491890434),(5,299752764268),(7,299752764268)]
def n111000000T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000000W
theorem n111000000V : n111000000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n111000000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n111000000B) n111000000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n111000000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[44362022469174620000,1274553897791175920520,-6215668557768934000000,9177530383593356000000,-9177530383593356000000,18355060767186712000000,-9177530383593356000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000100W : Witness := #[(0,41323128700),(2,294180301027),(4,54903007266),(5,277345277871),(7,277345277871),(9,54903007266)]
def n11100000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100000100W
theorem n11100000100V : n11100000100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n11100000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n11100000100B) n11100000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n11100000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[9954637524376900000,1954207267107373807060,-11337973215535399000000,23620168733744505000000,-33792614479784034000000,50862228730197645000000,-35646886863768750000000,8491480372576407000000,0,0,0,0,0,0,0,874101994200823440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100000100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100000100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000101W : Witness := #[(0,163060589490),(4,217936045364),(5,200533659891),(7,200533659891),(9,217936045364)]
def n11100000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100000101W
theorem n11100000101V : n11100000101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n11100000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n11100000101B) n11100000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n11100000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[28758448166622860000,3314754777022108755000,-18952026030675082000000,26690191603638352000000,12279478129765494000000,-39502478569430687000000,26690191603638352000000,-6672547900909588000000,0,0,0,0,0,0,0,3469724908472985760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100000101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110000010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100000100T n11100000101T
theorem n1110000010V : n1110000010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1110000010B := by
  change _ ∧ n11100000100T.valid _ _ (n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100000101T.valid _ _ (n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100000100B := by funext i; fin_cases i <;> rfl
  have R : n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100000100V,n11100000101V⟩

def n1110000011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000011W : Witness := #[(0,322562907212),(4,338718546394),(9,338718546394)]
def n1110000011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110000011W
theorem n1110000011V : n1110000011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1110000011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1110000011B) n1110000011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,581723000000,-612340000000,306170000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1110000011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[810915382269552948000,7060018789590196000000,-72593820144615686000000,197040368963956862000000,-207410914698901960000000,103705457349450980000000,-20741091469890196000000,0,0,0,0,0,0,0,0,5392683782171450960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110000011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110000011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110000010T n1110000011T
theorem n111000001V : n111000001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n111000001B := by
  change _ ∧ n1110000010T.valid _ _ (n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110000011T.valid _ _ (n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110000010B := by funext i; fin_cases i <;> rfl
  have R : n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000010V,n1110000011V⟩

def n11100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000000T n111000001T
theorem n11100000V : n11100000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n11100000B := by
  change _ ∧ n111000000T.valid _ _ (n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000001T.valid _ _ (n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000000B := by funext i; fin_cases i <;> rfl
  have R : n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000000V,n111000001V⟩

def n11100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100001W : Witness := #[(0,171242940826),(4,222633752886),(5,191744776701),(7,191744776701),(9,222633752886)]
def n11100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100001W
theorem n11100001V : n11100001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n11100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n11100001B) n11100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n11100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[81109997686474504000,2976347048708949805000,-18557677268619696000000,34081888060553310000000,-15524210791933614000000,945727783856145000000,0,0,0,0,0,0,0,0,0,3544516358297544240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100000T n11100001T
theorem n1110000V : n1110000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1110000B := by
  change _ ∧ n11100000T.valid _ _ (n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100001T.valid _ _ (n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100000B := by funext i; fin_cases i <;> rfl
  have R : n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100000V,n11100001V⟩

def n1110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001W : Witness := #[(0,371870435248),(4,314064782376),(9,314064782376)]
def n1110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001W
theorem n1110001V : n1110001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1110001B) n1110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1558598909690957392000,-5298039439194008000000,-9615721442005992000000,48078607210029960000000,-38462885768023968000000,9615721442005992000000,0,0,0,0,0,0,0,0,0,5000175149843115840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110000T n1110001T
theorem n111000V : n111000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n111000B := by
  change _ ∧ n1110000T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110000B := by funext i; fin_cases i <;> rfl
  have R : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000V,n1110001V⟩

def n111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001W : Witness := #[(0,371729895709),(4,314135052146),(9,314135052146)]
def n111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111001W
theorem n111001V : n111001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n111001B) n111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1556467813230673086000,-5292374501176535000000,0,19235745783108164000000,-9617872891554082000000,0,0,0,0,0,0,0,0,0,0,5001293903608122640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000T n111001T
theorem n11100V : n11100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n11100B := by
  change _ ∧ n111000T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111001T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000B := by funext i; fin_cases i <;> rfl
  have R : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000V,n111001V⟩

def n11101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101W : Witness := #[(0,371729895709),(4,314135052146),(9,314135052146)]
def n11101T : GridCover (Fin System.j5.ncut) Witness := .leaf n11101W
theorem n11101V : n11101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n11101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n11101B) n11101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n11101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1556467813230673086000,-5292374501176535000000,0,19235745783108164000000,-9617872891554082000000,0,0,0,0,0,0,0,0,0,0,5001293903608122640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100T n11101T
theorem n1110V : n1110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

def n1111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111W : Witness := #[(0,393892802349),(4,303053598825),(9,303053598825)]
def n1111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1111W
theorem n1111V : n1111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1111B) n1111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1892539015234762296000,-6185728023494358000000,9278592035225025000000,0,0,0,0,0,0,0,0,0,0,0,0,4824867858317013000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110T n1111T
theorem n111V : n111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n111B := by
  change _ ∧ n1110T.valid _ _ (n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1111T.valid _ _ (n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110B := by funext i; fin_cases i <;> rfl
  have R : n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110V,n1111V⟩

def n11B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n110T n111T
theorem n11V : n11T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n11B := by
  change _ ∧ n110T.valid _ _ (n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111T.valid _ _ (n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n110B := by funext i; fin_cases i <;> rfl
  have R : n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110V,n111V⟩

end HTTrees.Section8.CertJ5R2
