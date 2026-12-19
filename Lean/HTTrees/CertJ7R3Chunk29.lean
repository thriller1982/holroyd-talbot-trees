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

def n1111100010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010100W : Witness := #[(0,223496708),(2,479529749391),(12,520246753901)]
def n1111100010100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100010100W
theorem n1111100010100V : n1111100010100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1111100010100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1111100010100B) n1111100010100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[2445236342870258166,8159328745531949397980,-49031817119643421000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0],#[2445236342870258166,8159328745531949397980,-49031817119643421000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100010100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100010100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111100010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101W : Witness := #[(0,344918863673),(5,327540568164),(14,301490973843),(15,26049594321)]
def n1111100010101T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100010101W
theorem n1111100010101V : n1111100010101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1111100010101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1111100010101B) n1111100010101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,122468000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,122468000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[903290206103072807624,-5514141732403429000000,10028309575477188000000,-10028309575477188000000,20056619150954376000000,-10028309575477188000000,0,0,0,0,0,0,0,0,0,4799989555998588120000],#[1700850635429129807624,-5514141732403429000000,-10028309575477188000000,40113238301908752000000,-10028309575477188000000,-20056619150954376000000,10028309575477188000000,0,0,0,0,0,0,0,0,4799989555998588120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100010101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100010101W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110001011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001011W : Witness := #[(0,360748773583),(5,319625613208),(14,308783521567),(15,10842091641)]
def n111110001011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110001011W
theorem n111110001011V : n111110001011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n111110001011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n111110001011B) n111110001011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1231174227562182643328,-5391846522030047000000,0,19571954799178672000000,-9785977399589336000000,0,0,0,0,0,0,0,0,0,0,4916093041504756280000],#[1563126547334679643328,-5391846522030047000000,-9785977399589336000000,48929886997946680000000,-39143909598357344000000,9785977399589336000000,0,0,0,0,0,0,0,0,0,4916093041504756280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110001011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110001011W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111100011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2560,3072),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100011000W : Witness := #[(0,204796781985),(2,83642234576),(5,241363517948),(12,228833947543),(14,204669103504),(15,36694414444)]
def n1111100011000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100011000W
theorem n1111100011000V : n1111100011000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1111100011000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1111100011000B) n1111100011000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-61234000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[20112453764542454106,9065845377146610427280,-47633442078724480000000,78986387976613766000000,-42804489545723956000000,7006208971924031000000,0,0,0,0,0,0,0,0,0,3258504049830623360000],#[1143585340796490454106,1676018548132694427280,-40243615249710564000000,101155868463655514000000,-79753623690793536000000,21785862629951863000000,0,0,0,0,0,0,0,0,0,3258504049830623360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100011000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100011000W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111100011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2560,3072),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100011001W : Witness := #[(0,312609172350),(5,343695413825),(14,285295434653),(15,58399979172)]
def n1111100011001T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100011001W
theorem n1111100011001V : n1111100011001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1111100011001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1111100011001B) n1111100011001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,122468000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,122468000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[226697188266181239950,4693616702810050000000,-21045844970160050000000,21045844970160050000000,10522922485080025000000,-10522922485080025000000,0,0,0,0,0,0,0,0,0,4542142967840868520000],#[2014729350575305239950,-5829305782269975000000,-10522922485080025000000,42091689940320100000000,-10522922485080025000000,-21045844970160050000000,10522922485080025000000,0,0,0,0,0,0,0,0,4542142967840868520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100011001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100011001W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001101W : Witness := #[(0,309052014554),(5,345473992723),(14,301212497147),(15,44261495576)]
def n111110001101T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110001101W
theorem n111110001101V : n111110001101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n111110001101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n111110001101B) n111110001101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[251628795243320855818,5598379327750182000000,-31732131705600273000000,52886886176000455000000,-21154754470400182000000,0,0,0,0,0,0,0,0,0,0,4795555973077843480000],#[1606783005293712855818,-4978997907449909000000,-10577377235200091000000,52886886176000455000000,-42309508940800364000000,10577377235200091000000,0,0,0,0,0,0,0,0,0,4795555973077843480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110001101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110001101W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11111000111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2560,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000111W : Witness := #[(0,318252451416),(5,340873774292),(14,305355368979),(15,35518405313)]
def n11111000111T : GridCover (Fin System.j7.ncut) Witness := .leaf n11111000111W
theorem n11111000111V : n11111000111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n11111000111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n11111000111B) n11111000111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-183702000000,428638000000,-336787000000,91851000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-183702000000,428638000000,-336787000000,91851000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[441659935052521827672,5523833143946328000000,-31309597042494492000000,52182661737490820000000,-20873064694996328000000,0,0,0,0,0,0,0,0,0,0,4861513972655622360000],#[1529126950520642827672,5523833143946328000000,-62619194084988984000000,146111452864974296000000,-114801855822479804000000,31309597042494492000000,0,0,0,0,0,0,0,0,0,4861513972655622360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11111000111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11111000111W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110010W : Witness := #[(0,42933999455),(2,469896949918),(12,487169050627)]
def n111110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n111110010W
theorem n111110010V : n111110010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n111110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n111110010B) n111110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0],#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111110010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111110010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111100110000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100110000W : Witness := #[(0,223496708),(2,479529749391),(12,520246753901)]
def n1111100110000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100110000W
theorem n1111100110000V : n1111100110000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1111100110000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1111100110000B) n1111100110000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[2445236342870258166,8159328745531949397980,-49031817119643421000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0],#[2445236342870258166,8159328745531949397980,-49031817119643421000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100110000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100110000W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111100110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100110001W : Witness := #[(0,182558325065),(5,203570698822),(7,102575069323),(8,102575069323),(9,102575069323),(10,102575069323),(14,168060723664),(15,35509975159)]
def n1111100110001T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111100110001W
theorem n1111100110001V : n1111100110001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1111100110001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1111100110001B) n1111100110001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,122468000000,-122468000000,122468000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,122468000000,-122468000000,122468000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[100283801149929317836,-686805560386702830000,3092183188401500000000,-9373264983326082000000,15605989069189873000000,-6232724085863791000000,0,0,0,0,0,0,0,0,0,2675667891738757760000],#[1187492710593032317836,-6919529646250493830000,15509273651068291000000,-24930896343455164000000,37493059933304328000000,-24979254052515955000000,6232724085863791000000,0,0,0,0,0,0,0,0,2675667891738757760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111100110001W 30617000000061234000000 122468000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111100110001W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R3
