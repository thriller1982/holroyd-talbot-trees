module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111100W : Witness := #[(4,100791797457),(7,266138801695),(8,266138801695),(9,366930599152)]
def n101101111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111100W
theorem n101101111100V : n101101111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111100B) n101101111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[552023311156450159000,7112215803363216000000,-57038601840470705000000,117163146143682379000000,-78397774452217181000000,29507544303242291000000,-8148371691495815000000,0,0,0,0,0,0,0,0,5841843360203127680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110100W : Witness := #[(4,107382180058),(5,111555462890),(7,298930367591),(8,187374904702),(9,294757084759)]
def n10110111110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111110100W
theorem n10110111110100V : n10110111110100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111110100B) n10110111110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-122468000000,91851000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[47955363948603646000,8172431971141950600000,-52725846872634098000000,120346233202016470000000,-146131451417872496000000,164691700347874478000000,-139162028932953140000000,67742828794896223000000,-14889208521794781000000,0,0,0,0,0,0,4692780385314477560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3472),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111101010W : Witness := #[(4,98038417375),(5,153244276843),(7,319055814031),(8,165811537188),(9,263849954563)]
def n101101111101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111101010W
theorem n101101111101010V : n101101111101010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111101010B) n101101111101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-153085000000,153085000000,-183702000000,122468000000,-30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-91851000000,0,61234000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[14242146867657625000,3415705452563167320000,-14460411882289258000000,-1690237799331756000000,64999247408646377000000,-73077541467501748000000,48842659290935635000000,-42454603031412020000000,30995833373893137000000,-9768531858187127000000,0,0,0,0,0,4200712910604792920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111101010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3472,3488),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111101011W : Witness := #[(4,98985121875),(5,148315855755),(7,316781870668),(8,168466014914),(9,267451136788)]
def n101101111101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111101011W
theorem n101101111101011V : n101101111101011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111101011B) n101101111101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-122468000000,367404000000,-612340000000,520489000000,-214319000000,30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[20296199355674125000,3295591725808467200000,-14239897089862374000000,6678192375834236000000,6041436316815840000000,98262617460458352000000,-212265581771974700000000,178001016872617956000000,-67018770719509528000000,8188551455038196000000,0,0,0,0,0,4258046756619861920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101111101010T n101101111101011T
theorem n10110111110101V : n10110111110101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111110101B := by
  change _ ∧ n101101111101010T.valid _ _ (n10110111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111101011T.valid _ _ (n10110111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101111101010B := by funext i; fin_cases i <;> rfl
  have R : n10110111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111101010V,n101101111101011V⟩

def n1011011111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111110100T n10110111110101T
theorem n1011011111010V : n1011011111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111010B := by
  change _ ∧ n10110111110100T.valid _ _ (n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111110101T.valid _ _ (n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111110100B := by funext i; fin_cases i <;> rfl
  have R : n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111110100V,n10110111110101V⟩

def n10110111110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110110W : Witness := #[(4,98343171081),(7,267771219279),(8,267771219279),(9,366114390360)]
def n10110111110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111110110W
theorem n10110111110110V : n10110111110110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111110110B) n10110111110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,183702000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[584098797717488247000,7096395228347880000000,-65586811365321144000000,178187325571941957000000,-246785109806250078000000,272214731254541295000000,-209638892758207128000000,94027405682599338000000,-19407675710317263000000,0,0,0,0,0,0,5828848630619102400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111110110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3504),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111101110W : Witness := #[(4,99173410129),(5,148401871738),(7,316685017160),(8,168283145422),(9,267456555551)]
def n101101111101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111101110W
theorem n101101111101110V : n101101111101110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111101110B) n101101111101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,91851000000,153085000000,-459255000000,428638000000,-183702000000,30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,214319000000,-306170000000,214319000000,-61234000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[17507638847286023000,3303191829901348120000,-14239565277390066000000,6681489552222214000000,4521683427248259000000,105800747381073369000000,-227326351168865470000000,193064253914562849000000,-74553105744936254000000,9695945170387720000000,0,0,0,0,0,4258133027878582840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111101110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3504,3520),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111101111W : Witness := #[(4,101560280514),(5,143795824600),(7,313558421191),(8,169762596590),(9,271322877105)]
def n101101111101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111101111W
theorem n101101111101111V : n101101111101111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111101111B) n101101111101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[3489228643684518000,3231299575610489000000,-14002814943413664000000,-2586251306562124000000,69787778577796053000000,-79387996759400900000000,48001090908024235000000,-34521495766576202000000,24921277584971355000000,-8307092528323785000000,0,0,0,0,0,4319688114728368200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111101111W 30617000000000000000000 30617000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101111101110T n101101111101111T
theorem n10110111110111V : n10110111110111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111110111B := by
  change _ ∧ n101101111101110T.valid _ _ (n10110111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111101111T.valid _ _ (n10110111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101111101110B := by funext i; fin_cases i <;> rfl
  have R : n10110111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111101110V,n101101111101111V⟩

def n1011011111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111110110T n10110111110111T
theorem n1011011111011V : n1011011111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111011B := by
  change _ ∧ n10110111110110T.valid _ _ (n1011011111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111110111T.valid _ _ (n1011011111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111110110B := by funext i; fin_cases i <;> rfl
  have R : n1011011111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111110110V,n10110111110111V⟩

def n101101111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011111010T n1011011111011T
theorem n101101111101V : n101101111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111101B := by
  change _ ∧ n1011011111010T.valid _ _ (n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111011T.valid _ _ (n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011111010B := by funext i; fin_cases i <;> rfl
  have R : n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111010V,n1011011111011V⟩

def n10110111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111100T n101101111101T
theorem n10110111110V : n10110111110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111110B := by
  change _ ∧ n101101111100T.valid _ _ (n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111101T.valid _ _ (n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111100B := by funext i; fin_cases i <;> rfl
  have R : n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111100V,n101101111101V⟩

end HTTrees.Section8.CertJ5R6
