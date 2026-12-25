module

public import HTTrees.Section8RowsFnCached
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(1024,2048),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111110W : Witness := #[(0,61737828427),(2,439459606405),(12,498802565168)]
def n101111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111110W
theorem n101111110V : n101111110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n101111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n101111110B) n101111110W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[684231663971428660688,6791205599734249220900,-32360579643944083000000,45815514413245968000000,-15271838137748656000000,0,0,0,0,0,0,0,0,0,0,0],#[684231663971428660688,6791205599734249220900,-32360579643944083000000,45815514413245968000000,-15271838137748656000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,1536),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111110W : Witness := #[(0,14585943958),(2,130174602883),(5,1411526951),(6,284138799752),(7,284138799752),(9,284138799752),(15,1411526951)]
def n1011111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111110W
theorem n1011111110V : n1011111110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1011111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1011111110B) n1011111110W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-61234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,91851000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[140528117475096751466,-425151105210592312260,4071989257786345000000,43216720658767000000,-43216720658767000000,0,0,0,0,0,0,0,0,0,0,0],#[183744838133863751466,-425151105210592312260,4115205978445112000000,-17398955264013968000000,26011999454703418000000,-8656260911348217000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(3072,3584),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111111000W : Witness := #[(0,21432330957),(2,438770687085),(12,539796981958)]
def n1011111111000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111111000W
theorem n1011111111000V : n1011111111000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1011111111000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1011111111000B) n1011111111000W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0],#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111111000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3072,3584),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111111001W : Witness := #[(0,209474087171),(5,184149036801),(6,140742613076),(7,140742613076),(9,140742613076),(14,177324418235),(15,6824618566)]
def n1011111111001T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111111001W
theorem n1011111111001V : n1011111111001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1011111111001B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1011111111001B) n1011111111001W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,61234000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[560668914775916948566,-2366606123836624520000,0,5638091059736217000000,5638091059736217000000,-5638091059736217000000,0,0,0,0,0,0,0,0,0,2823153690812517400000],#[769618261411138948566,-2366606123836624520000,-4309116584547892000000,15585298704020326000000,0,-11276182119472434000000,5638091059736217000000,0,0,0,0,0,0,0,0,2823153690812517400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111111001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(3072,3584),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111111010W : Witness := #[(0,21432330957),(2,438770687085),(12,539796981958)]
def n1011111111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111111010W
theorem n1011111111010V : n1011111111010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1011111111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1011111111010B) n1011111111010W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0],#[237509057113196561828,9175580503251092291300,-52674014659950899000000,99161785179648516000000,-66107856786432344000000,16526964196608086000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3072,3584),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111111011W : Witness := #[(0,256921130485),(5,204409930259),(6,111419669666),(7,111419669666),(9,111419669666),(14,204409930259)]
def n1011111111011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111111011W
theorem n1011111111011V : n1011111111011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1011111111011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1011111111011B) n1011111111011W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,91851000000,-61234000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[935339090484816543394,-3255922728877902820000,0,6258418834739803000000,6258418834739803000000,-6258418834739803000000,0,0,0,0,0,0,0,0,0,3254377794064697560000],#[935339090484816543394,-3255922728877902820000,-3411336026163922000000,22186592530383331000000,-12516837669479606000000,-6258418834739803000000,6258418834739803000000,0,0,0,0,0,0,0,0,3254377794064697560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111111011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111111111W : Witness := #[(0,204538931647),(5,171763871418),(6,150644441839),(7,150644441839),(9,150644441839),(14,171763871418)]
def n10111111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111111111W
theorem n10111111111V : n10111111111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n10111111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n10111111111B) n10111111111W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[660165147552308594188,-2056735984142019030000,-5258894451204906000000,21035577804819624000000,-10517788902409812000000,0,0,0,0,0,0,0,0,0,0,2734625114626551120000],#[660165147552308594188,-2056735984142019030000,-4612280875784663000000,20388964229399381000000,-15776683353614718000000,5258894451204906000000,0,0,0,0,0,0,0,0,0,2734625114626551120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11000B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(2048,4096),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11000W : Witness := #[(0,137931034483),(12,862068965517)]
def n11000T : GridCover (Fin System.j7.ncut) Witness := .leaf n11000W
theorem n11000V : n11000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n11000B) n11000W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,27861470000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,27861470000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1528685694830261514022,19795474137916918990000,-52787931034467978000000,26393965517233989000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1528685694830261514022,19795474137916918990000,-52787931034467978000000,26393965517233989000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1100100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(0,1024),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100100W : Witness := #[(2,286827578580),(3,21414327791),(4,55337008246),(7,103768263100),(8,159105271346),(9,159105271346),(10,159105271346),(11,55337008246)]
def n1100100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1100100W
theorem n1100100V : n1100100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1100100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1100100B) n1100100W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[275604955791171219036,-2207469409837012167600,10476053154851642000000,-4871326092800482000000,0,0,0,0,0,0,0,0,0,0,0,0],#[931247429768218219036,-2207469409837012167600,-2443671942082022000000,8048399004133182000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1100100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1100100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11001010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(1024,2048),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001010W : Witness := #[(1,80771640947),(2,139825780891),(3,17186501353),(4,129173297349),(8,129173297349),(9,129173297349),(10,167956494037),(11,167956494037),(16,38783196688)]
def n11001010T : GridCover (Fin System.j7.ncut) Witness := .leaf n11001010W
theorem n11001010V : n11001010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11001010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n11001010B) n11001010W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,-11234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[239181307043389048002,377704632685288677980,-2441326623332423000000,3954898844934333000000,0,0,0,0,0,0,0,0,0,0,0,1458276081655439580000],#[765380418968190048002,377704632685288677980,-11931172892142430000000,22541967936609502000000,-7909797689868666000000,0,0,0,0,0,0,0,0,0,0,1458276081655439580000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11001010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11001010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R6
