module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1110001110000110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2624),(2688,2816),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110000110T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110001110000110V : n1110001110000110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110000110B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110001110000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2688,2816),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110000111W : Witness := #[(4,215785182412),(5,13397457153),(7,176322226382),(8,176322226382),(11,215785182412),(14,202387725259)]
def n1110001110000111T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110001110000111W
theorem n1110001110000111V : n1110001110000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110000111B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110001110000111B) n1110001110000111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,0,0,0,14971651766,-30617000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,14971651766,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,336787000000,-581723000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,15920840000],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1136338495330941950006,-1475576326442497000000,-17791467573647300000000,55768544858293227000000,-51168134632272642000000,25584067316136321000000,-6196504984254803000000,0,0,0,0,0,0,0,0,3222182591812497560000],#[1136338495330941950006,-1475576326442497000000,-18201657519300701000000,61554859896894629000000,-73903204841024849000000,61122337439051535000000,-30572334975620614000000,6196504984254803000000,0,0,0,0,0,0,0,3222182591812497560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110001110000111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110001110000111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2560,2816),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110001W : Witness := #[(0,279267324177),(4,240244225274),(11,240244225274),(14,235027145865),(15,5217079409)]
def n1110001110001T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110001110001W
theorem n1110001110001V : n1110001110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110001B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110001110001B) n1110001110001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1252461680253219289884,-4154527816291267000000,-7355557445214058000000,36777787226070290000000,-29422229780856232000000,7355557445214058000000,0,0,0,0,0,0,0,0,0,3741829584973326600000],#[1412193000518572289884,-4154527816291267000000,-14711114890428116000000,66200017006926522000000,-73555574452140580000000,36777787226070290000000,-7355557445214058000000,0,0,0,0,0,0,0,0,3741829584973326600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110001110001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110001110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2816),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110010T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110001110010V : n1110001110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110010B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1110001110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2560,2816),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110011W : Witness := #[(0,279267324177),(4,240244225274),(11,240244225274),(14,235027145865),(15,5217079409)]
def n1110001110011T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110001110011W
theorem n1110001110011V : n1110001110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110001110011B) n1110001110011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1252461680253219289884,-4154527816291267000000,-7355557445214058000000,36777787226070290000000,-29422229780856232000000,7355557445214058000000,0,0,0,0,0,0,0,0,0,3741829584973326600000],#[1412193000518572289884,-4154527816291267000000,-14711114890428116000000,66200017006926522000000,-73555574452140580000000,36777787226070290000000,-7355557445214058000000,0,0,0,0,0,0,0,0,3741829584973326600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110001110011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110001110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2816,3072),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110100W : Witness := #[(4,223309936179),(5,53732543076),(7,165035095731),(8,165035095731),(11,223309936179),(14,169577393103)]
def n1110001110100T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110001110100W
theorem n1110001110100V : n1110001110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110100B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110001110100B) n1110001110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,0,0,0,14971651766,-30617000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,14971651766,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1287877493427725639844,-6957911960115129000000,10522973607907626000000,-5191951044634551000000,10105759051992054000000,-5052879525996027000000,0,0,0,0,0,0,0,0,0,2699814543209966520000],#[1287877493427725639844,-6957911960115129000000,14069795381184285000000,-20767804178538204000000,28971870728611491000000,-11889959841988470000000,0,0,0,0,0,0,0,0,0,2699814543209966520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110001110100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110001110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2816,3072),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110101W : Witness := #[(0,253736737233),(4,248754420922),(5,26719757029),(11,248754420922),(14,222034663894)]
def n1110001110101T : GridCover (Fin System.j2.ncut) Witness := .leaf n1110001110101W
theorem n1110001110101V : n1110001110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110101B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1110001110101B) n1110001110101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1184520660939613453804,-3464959793605359000000,-6798035304442598000000,33990176522212990000000,-27192141217770392000000,6798035304442598000000,0,0,0,0,0,0,0,0,0,3534978358310150960000],#[1184520660939613453804,-3464959793605359000000,-7616114105368874000000,40788211826655588000000,-45950089529245634000000,26374062416844116000000,-6798035304442598000000,0,0,0,0,0,0,0,0,3534978358310150960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1110001110101W 30617000000000000000000 122468000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1110001110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2816,3072),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110110T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1110001110110V : n1110001110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110110B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

end HTTrees.Section8.CertJ2R1
