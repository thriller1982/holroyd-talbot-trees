module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011011111111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3568),(2016,2032)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111100W : Witness := #[(4,92634865275),(7,271576756483),(8,271576756483),(9,364211621758)]
def n1011011111111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111111100W
theorem n1011011111111100V : n1011011111111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111111100B) n1011011111111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-122468000000,612340000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0],#[0,30617000000,0,0,-214319000000,857276000000,-1714552000000,2143190000000,-1714552000000,857276000000,-244936000000,30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[658874062723719925000,7059513864535314000000,-74833789979160099000000,221858907724489636000000,-310486227140005082000000,279869227140035699000000,-152310042171310859000000,47052991649315391000000,-8314865553240011000000,0,0,0,0,0,0,5798554956149636720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111111100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3560),(2032,2040)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111110100W : Witness := #[(4,87121529337),(7,275252313775),(8,275252313775),(9,362373843112)]
def n101101111111110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111111110100W
theorem n101101111111110100V : n101101111111110100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111111110100B) n101101111111110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,398021000000,-428638000000,0,428638000000,-428638000000,183702000000,-30617000000,0,0,0,0,0],#[0,30617000000,0,0,-244936000000,1102212000000,-2571828000000,3857742000000,-3857742000000,2571828000000,-1102212000000,275553000000,-30617000000,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,91851000000,-122468000000,91851000000,-30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111111110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[731095343405459719000,7023892201039896000000,-84274000908491750000000,300293802907142983000000,-609440206404851529000000,932774010220547496000000,-1028568011583315738000000,781506009084978734000000,-388085604678778438000000,115316201408177521000000,-16854800181698350000000,0,0,0,0,5769295976371254080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111111110100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111111110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011111111101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3556),(2040,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111101010W : Witness := #[(0,197313136398),(4,233660731168),(5,167682700633),(7,167682700633),(9,233660731168)]
def n1011011111111101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111111101010W
theorem n1011011111111101010V : n1011011111111101010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111111101010B) n1011011111111101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-642957000000,642957000000,-642957000000,642957000000,-459255000000,183702000000,-30617000000,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,91851000000,-91851000000,0,61234000000,-30617000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111111101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1062260102524108000,2184347351733781920000,-10267882490561122000000,-1093842523500371000000,64721186827757198000000,-114966756757062437000000,129274737969403749000000,-129274737969403749000000,107812766150891781000000,-62701137466867103000000,23649656865512710000000,-5133941245280561000000,0,0,0,3720075115208741120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111111101010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111111101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011111111101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3556,3560),(2040,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111101011W : Witness := #[(0,196868089078),(4,233218053130),(5,168347902331),(7,168347902331),(9,233218053130)]
def n1011011111111101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111111101011W
theorem n1011011111111101011V : n1011011111111101011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111111101011B) n1011011111111101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,398021000000,-428638000000,0,428638000000,-428638000000,183702000000,-30617000000,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-91851000000,367404000000,-612340000000,520489000000,-214319000000,30617000000,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111111101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[270769105105922000,2204056802998787440000,-10308615451336454000000,-1182048911642261000000,59865563301005741000000,-72160308159355178000000,-21421311398043630000000,157845553751529698000000,-214969050812979378000000,152313277609589932000000,-55137367654436697000000,7140437132681210000000,0,0,0,3713027308994229200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111111101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111111101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3560),(2040,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011111111101010T n1011011111111101011T
theorem n101101111111110101V : n101101111111110101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111110101B := by
  change _ ∧ n1011011111111101010T.valid _ _ (n101101111111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111111101011T.valid _ _ (n101101111111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011111111101010B := by funext i; fin_cases i <;> rfl
  have R : n101101111111110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011111111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111111101010V,n1011011111111101011V⟩

def n10110111111111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3560),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111111110100T n101101111111110101T
theorem n10110111111111010V : n10110111111111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111111010B := by
  change _ ∧ n101101111111110100T.valid _ _ (n10110111111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111110101T.valid _ _ (n10110111111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111111110100B := by funext i; fin_cases i <;> rfl
  have R : n10110111111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111111110100V,n101101111111110101V⟩

def n101101111111110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3560,3568),(2032,2040)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111110110W : Witness := #[(4,85118587066),(7,276587608623),(8,276587608623),(9,361706195689)]
def n101101111111110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111111110110W
theorem n101101111111110110V : n101101111111110110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111111110110B) n101101111111110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-122468000000,612340000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0],#[0,30617000000,0,0,-244936000000,1102212000000,-2571828000000,3857742000000,-3857742000000,2571828000000,-1102212000000,275553000000,-30617000000,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-61234000000,183702000000,-214319000000,122468000000,-30617000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111111110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[757332644667448942000,7010951191039887000000,-84682828132103910000000,293133767209552738000000,-553044458638875137000000,770613736002145581000000,-792762453188965807000000,599947968792715311000000,-323100711736972130000000,112043696879323580000000,-19542641406620504000000,0,0,0,0,5758666468573258760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111111110110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111111110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111111111011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3560,3564),(2040,2044)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111111011100W : Witness := #[(4,81545509877),(7,278969660082),(8,278969660082),(9,360515169959)]
def n10110111111111011100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111111111011100W
theorem n10110111111111011100V : n10110111111111011100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111111011100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111111111011100B) n10110111111111011100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,367404000000,-214319000000,-642957000000,1500233000000,-1500233000000,826659000000,-244936000000,30617000000,0,0,0,0],#[0,30617000000,0,0,-275553000000,1377765000000,-3674040000000,6429570000000,-7715484000000,6429570000000,-3674040000000,1377765000000,-306170000000,30617000000,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-61234000000,214319000000,-306170000000,214319000000,-61234000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111111111011100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[804137739342593699000,6987865539315297000000,-93953354910036534000000,380806777391954354000000,-933489013893538855000000,1733866458794310582000000,-2353827230502721568000000,2289439698137666767000000,-1553844109567817416000000,692232664667045689000000,-175817639406420098000000,17082428165461188000000,0,0,0,5739704338490045560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111111111011100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111111111011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111111111011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3560,3564),(2044,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111111011101W : Witness := #[(0,375862366573),(4,312068816713),(9,312068816713)]
def n10110111111111011101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111111111011101W
theorem n10110111111111011101V : n10110111111111011101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111111011101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111111111011101B) n10110111111111011101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,367404000000,-214319000000,-642957000000,1500233000000,-1500233000000,826659000000,-244936000000,30617000000,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-61234000000,214319000000,-275553000000,122468000000,30617000000,-30617000000,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111111111011101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1246501447406607473000,-5458948203017462000000,0,19109221922603842000000,-9554610961301921000000,0,-19109221922603842000000,66882276729113447000000,-85991498651717289000000,38218443845207684000000,9554610961301921000000,-9554610961301921000000,0,0,0,4968397699876998920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111111111011101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111111111011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011111111101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3560,3564),(2040,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111111111011100T n10110111111111011101T
theorem n1011011111111101110V : n1011011111111101110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111101110B := by
  change _ ∧ n10110111111111011100T.valid _ _ (n1011011111111101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111111011101T.valid _ _ (n1011011111111101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111111101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111111111011100B := by funext i; fin_cases i <;> rfl
  have R : n1011011111111101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111111111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111111111011100V,n10110111111111011101V⟩

def n1011011111111101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3564,3568),(2040,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111101111W : Witness := #[(0,376027203367),(4,311986398316),(9,311986398316)]
def n1011011111111101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111111101111W
theorem n1011011111111101111V : n1011011111111101111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111111101111B) n1011011111111101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-122468000000,612340000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-30617000000,61234000000,0,-91851000000,91851000000,-30617000000,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111111101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1249099392396589610000,-5465592526928411000000,0,19104175114481944000000,-9552087557240972000000,0,-9552087557240972000000,19104175114481944000000,0,-28656262671722916000000,28656262671722916000000,-9552087557240972000000,0,0,0,4967085529765305440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111111101111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111111101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3560,3568),(2040,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011111111101110T n1011011111111101111T
theorem n101101111111110111V : n101101111111110111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111110111B := by
  change _ ∧ n1011011111111101110T.valid _ _ (n101101111111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111111101111T.valid _ _ (n101101111111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011111111101110B := by funext i; fin_cases i <;> rfl
  have R : n101101111111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011111111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111111101110V,n1011011111111101111V⟩

def n10110111111111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3560,3568),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111111110110T n101101111111110111T
theorem n10110111111111011V : n10110111111111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111111011B := by
  change _ ∧ n101101111111110110T.valid _ _ (n10110111111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111110111T.valid _ _ (n10110111111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111111110110B := by funext i; fin_cases i <;> rfl
  have R : n10110111111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111111110110V,n101101111111110111V⟩

def n1011011111111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3568),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111111111010T n10110111111111011T
theorem n1011011111111101V : n1011011111111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111101B := by
  change _ ∧ n10110111111111010T.valid _ _ (n1011011111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111111011T.valid _ _ (n1011011111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111111111010B := by funext i; fin_cases i <;> rfl
  have R : n1011011111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111111111010V,n10110111111111011V⟩

def n101101111111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3568),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011111111100T n1011011111111101T
theorem n101101111111110V : n101101111111110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111110B := by
  change _ ∧ n1011011111111100T.valid _ _ (n101101111111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111111101T.valid _ _ (n101101111111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011111111100B := by funext i; fin_cases i <;> rfl
  have R : n101101111111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111111100V,n1011011111111101V⟩

end HTTrees.Section8.CertJ5R6
