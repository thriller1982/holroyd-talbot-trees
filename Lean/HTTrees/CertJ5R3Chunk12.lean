module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111000000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000000W : Witness := #[(0,8460830135),(2,394717127185),(5,298411021340),(7,298411021340)]
def n111000000T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000000W
theorem n111000000V : n111000000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n111000000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n111000000B) n111000000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n111000000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[93774375520072790000,1268848783849363009300,-6187846197710415000000,9136450240366780000000,-9136450240366780000000,18272900480733560000000,-9136450240366780000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
def n11100000100W : Witness := #[(0,4247486942),(2,403781006075),(5,295985753492),(7,295985753492)]
def n11100000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100000100W
theorem n11100000100V : n11100000100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n11100000100B) n11100000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n11100000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[47076401388563468000,1239776649266778233500,-5761828566330853000000,9062195814664564000000,-18124391629329128000000,45310979073322820000000,-36248783258658256000000,9062195814664564000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n1110000010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3296),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000010100W : Witness := #[(0,51631059363),(2,281395716535),(4,63650989692),(5,269835622359),(7,269835622359),(9,63650989692)]
def n1110000010100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110000010100W
theorem n1110000010100V : n1110000010100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110000010100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1110000010100B) n1110000010100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1110000010100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[33323835771124062000,1930936036602665892300,-9856424197778875000000,16056766655365359000000,-24784671749296509000000,64610003490889707000000,-74820363092055174000000,39358983897427551000000,-8261557249765503000000,0,0,0,0,0,0,1013377222727981280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110000010100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110000010100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110000010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3296,3328),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000010101W : Witness := #[(0,166400953937),(4,214517921524),(5,202281601507),(7,202281601507),(9,214517921524)]
def n1110000010101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110000010101W
theorem n1110000010101V : n1110000010101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110000010101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1110000010101B) n1110000010101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,153085000000,-183702000000,122468000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1110000010101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[27996050103631018000,3274716805681639920000,-18954406789979946000000,32839476016501540000000,-20452964429821902000000,26646220223161721000000,-39407371219801848000000,26271580813201232000000,-6567895203300308000000,0,0,0,0,0,0,3415305505716160160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110000010101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110000010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000001010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000001010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110000010100T n1110000010101T
theorem n111000001010V : n111000001010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n111000001010B := by
  change _ ∧ n1110000010100T.valid _ _ (n111000001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110000010101T.valid _ _ (n111000001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110000010100B := by funext i; fin_cases i <;> rfl
  have R : n111000001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110000010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000010100V,n1110000010101V⟩

def n111000001011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(2112,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000001011W : Witness := #[(0,214830407831),(4,263847658369),(5,128737137716),(7,128737137716),(9,263847658369)]
def n111000001011T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000001011W
theorem n111000001011V : n111000001011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n111000001011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n111000001011B) n111000001011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,581723000000,-612340000000,306170000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n111000001011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[147090829123528594000,9295170884794797960000,-64430656184887255000000,153486251369389787000000,-153681385234771916000000,76840692617385958000000,-16156447512567346000000,0,0,0,0,0,0,0,0,4200676353267509960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000001011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000001011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000001010T n111000001011T
theorem n11100000101V : n11100000101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100000101B := by
  change _ ∧ n111000001010T.valid _ _ (n11100000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000001011T.valid _ _ (n11100000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000001010B := by funext i; fin_cases i <;> rfl
  have R : n11100000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000001010V,n111000001011V⟩

def n1110000010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100000100T n11100000101T
theorem n1110000010V : n1110000010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110000010B := by
  change _ ∧ n11100000100T.valid _ _ (n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100000101T.valid _ _ (n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100000100B := by funext i; fin_cases i <;> rfl
  have R : n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100000100V,n11100000101V⟩

def n1110000011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000011W : Witness := #[(0,214830407831),(4,263847658369),(5,128737137716),(7,128737137716),(9,263847658369)]
def n1110000011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110000011W
theorem n1110000011V : n1110000011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110000011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1110000011B) n1110000011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,581723000000,-612340000000,306170000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1110000011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[147090829123528594000,9295170884794797960000,-64430656184887255000000,153486251369389787000000,-153681385234771916000000,76840692617385958000000,-16156447512567346000000,0,0,0,0,0,0,0,0,4200676353267509960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110000011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n111000001V : n111000001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n111000001B := by
  change _ ∧ n1110000010T.valid _ _ (n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110000011T.valid _ _ (n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110000010B := by funext i; fin_cases i <;> rfl
  have R : n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000010V,n1110000011V⟩

def n11100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000000T n111000001T
theorem n11100000V : n11100000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100000B := by
  change _ ∧ n111000000T.valid _ _ (n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000001T.valid _ _ (n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000000B := by funext i; fin_cases i <;> rfl
  have R : n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000000V,n111000001V⟩

def n11100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100001W : Witness := #[(0,167241043911),(4,213338862343),(5,203040615702),(7,203040615702),(9,213338862343)]
def n11100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100001W
theorem n11100001V : n11100001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n11100001B) n11100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n11100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[47289946532198234000,3241944408416013120000,-18964785010251899000000,32658979741778155000000,-13694194731526256000000,315301417407497000000,0,0,0,0,0,0,0,0,0,3396533893144928120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1110000V : n1110000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110000B := by
  change _ ∧ n11100000T.valid _ _ (n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100001T.valid _ _ (n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100000B := by funext i; fin_cases i <;> rfl
  have R : n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100000V,n11100001V⟩

end HTTrees.Section8.CertJ5R3
