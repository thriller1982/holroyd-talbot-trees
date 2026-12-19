module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n110011111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(1536,2048),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110011111010W : Witness := #[(2,29339539503),(4,78809281722),(8,110007444092),(9,110007444092),(10,250215190771),(11,250215190771),(14,31198162370),(16,140207746679)]
def n110011111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n110011111010W
theorem n110011111010V : n110011111010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n110011111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n110011111010B) n110011111010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-91851000000,306170000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[360939934905467654006,8222064862387747351340,-32580096241250236000000,38726319639566820000000,-12908773213188940000000,0,0,0,0,0,0,0,0,0,0,2728926053023681160000],#[360939934905467654006,7266870725105457351340,-47007682041591582000000,97189262742780441000000,-68928261064943976000000,17232065266235994000000,0,0,0,0,0,0,0,0,0,2728926053023681160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110011111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110011111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1100111110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(3072,3584),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100111110110W : Witness := #[(0,21432330957),(2,438770687085),(12,539796981958)]
def n1100111110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1100111110110W
theorem n1100111110110V : n1100111110110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1100111110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1100111110110B) n1100111110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0],#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1100111110110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1100111110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1100111110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(3072,3584),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100111110111W : Witness := #[(0,92902325361),(7,105389916956),(8,115646699419),(9,115646699419),(10,260398064252),(11,155008147297),(14,10256782463),(16,144751364834)]
def n1100111110111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1100111110111W
theorem n1100111110111V : n1100111110111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1100111110111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1100111110111B) n1100111110111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[83274009267249006456,3096450433052099320000,-7972607533203484000000,0,9491768891584498000000,-4745884445792249000000,0,0,0,0,0,0,0,0,0,2467859911811969480000],#[83274009267249006456,2782418524382428320000,-17389743071857327000000,29845201327211964000000,-4985283001531265000000,-10696898341265224000000,4745884445792249000000,0,0,0,0,0,0,0,0,2467859911811969480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1100111110111W 30617000000030617000000 30617000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1100111110111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1100111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100111111W : Witness := #[(0,247463480821),(2,71350667205),(5,122643981938),(7,170296462994),(8,47652481055),(9,47652481055),(10,170296462994),(16,122643981938)]
def n1100111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1100111111W
theorem n1100111111V : n1100111111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1100111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1100111111B) n1100111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[55869453922309066638,2453459413572933264900,-6784414224667559000000,3754990794995746000000,0,0,0,0,0,0,0,0,0,0,0,1952595213397787920000],#[55869453922309066638,994483401111998264900,-6784414224667559000000,12723948397478790000000,-3754990794995746000000,0,0,0,0,0,0,0,0,0,0,1952595213397787920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1100111111W 30617000000000000000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1100111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11010B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(2048,4096),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11010W : Witness := #[(0,137931034483),(12,862068965517)]
def n11010T : GridCover (Fin System.j7.ncut) Witness := .leaf n11010W
theorem n11010V : n11010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n11010B) n11010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1528685694830261514022,19795474137916918990000,-52787931034467978000000,26393965517233989000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1528685694830261514022,19795474137916918990000,-52787931034467978000000,26393965517233989000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(0,1024),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101100W : Witness := #[(0,54281225995),(2,319974954608),(3,17650269872),(7,152023387381),(8,152023387381),(9,152023387381),(10,152023387381)]
def n1101100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101100W
theorem n1101100V : n1101100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1101100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1101100B) n1101100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[158482117866244661846,-1224111576462282431760,9796673185233136000000,-4654500051444077000000,0,0,0,0,0,0,0,0,0,0,0,0],#[698880430537268661846,-1224111576462282431760,-4166826969099095000000,9309000102888154000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n110110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110100W : Witness := #[(0,61737828427),(2,439459606405),(12,498802565168)]
def n110110100T : GridCover (Fin System.j7.ncut) Witness := .leaf n110110100W
theorem n110110100V : n110110100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n110110100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n110110100B) n110110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[684231663971428660688,6791205599734249220900,-32360579643944083000000,45815514413245968000000,-15271838137748656000000,0,0,0,0,0,0,0,0,0,0,0],#[684231663971428660688,6791205599734249220900,-32360579643944083000000,45815514413245968000000,-15271838137748656000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101010W : Witness := #[(0,47779173267),(2,336487650879),(3,17554660116),(7,149544628934),(8,149544628934),(9,149544628934),(10,149544628934)]
def n1101101010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101101010W
theorem n1101101010V : n1101101010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1101101010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1101101010B) n1101101010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[88818090337000333444,-1290089046692987907380,5723634502890065000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[626289119108572333444,-1290089046692987907380,-3433581305254491000000,4578607904072278000000,9157215808144556000000,-4578607904072278000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101101010W 30616999999938766000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11011010110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1024,1536),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011010110W : Witness := #[(0,197992676411),(2,163309559503),(3,9263731594),(5,84469516185),(7,157358508123),(8,72888991937),(9,72888991937),(10,157358508123),(16,84469516185)]
def n11011010110T : GridCover (Fin System.j7.ncut) Witness := .leaf n11011010110W
theorem n11011010110V : n11011010110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11011010110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n11011010110B) n11011010110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-91851000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[111307213060258436452,607454477552756761340,-2758560747805084000000,3295324998776943000000,-354560910870399000000,0,0,0,0,0,0,0,0,0,0,1344825652058795400000],#[394934883273756436452,607454477552756761340,-9453487546210471000000,17748861328290765000000,-5881528175782471000000,354560910870399000000,0,0,0,0,0,0,0,0,0,1344825652058795400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11011010110W 30616999999938766000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11011010110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101101011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2560,3072),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101011100W : Witness := #[(0,21432330957),(2,438770687085),(12,539796981958)]
def n1101101011100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101101011100W
theorem n1101101011100V : n1101101011100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1101101011100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1101101011100B) n1101101011100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0],#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101101011100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101101011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R6
