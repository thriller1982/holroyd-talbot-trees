module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3552),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111100W : Witness := #[(4,95190541134),(7,269872972577),(8,269872972577),(9,365063513711)]
def n10110111111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111111100W
theorem n10110111111100V : n10110111111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111111100B) n10110111111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[625396294341744458000,7076026086260313000000,-66101606411120072000000,171082913623599536000000,-195871016027769563000000,146294811219429509000000,-60753354407629741000000,8262700801390009000000,0,0,0,0,0,0,0,5812117791630637240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111111100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011111110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3536),(2016,2032)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111110100W : Witness := #[(4,86453350150),(7,275697766566),(8,275697766566),(9,362151116717)]
def n1011011111110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111110100W
theorem n1011011111110100V : n1011011111110100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111110100B) n1011011111110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,244936000000,-153085000000,-153085000000,275553000000,-153085000000,30617000000,0,0,0,0,0,0],#[0,30617000000,0,0,-214319000000,857276000000,-1714552000000,2143190000000,-1714552000000,857276000000,-244936000000,30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,91851000000,-122468000000,91851000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[739848076265082050000,7019575095325611000000,-75969346670560998000000,241642962973780550000000,-427345810390707434000000,581931445953402597000000,-559255272618122098000000,345582367422768381000000,-120821481486890275000000,16882077037902444000000,0,0,0,0,0,5765749985072682280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111110100W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011111110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3536),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111110101W : Witness := #[(4,100728980524),(5,147615452082),(7,315385830345),(8,167770378263),(9,268499358786)]
def n1011011111110101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111110101W
theorem n1011011111110101V : n1011011111110101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111110101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111110101B) n1011011111110101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,244936000000,-153085000000,-153085000000,275553000000,-153085000000,30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,91851000000,-91851000000,0,61234000000,-30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111110101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[75511113044388000,3321767853474874680000,-14175710264067459000000,-2871046199443806000000,60808054005480996000000,-23618905234511439000000,-72942774442217211000000,86905511709055785000000,-31839550102462401000000,1435523099721903000000,0,0,0,0,0,4274735331334500240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111110101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3536),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011111110100T n1011011111110101T
theorem n101101111111010V : n101101111111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111010B := by
  change _ ∧ n1011011111110100T.valid _ _ (n101101111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111110101T.valid _ _ (n101101111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011111110100B := by funext i; fin_cases i <;> rfl
  have R : n101101111111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111110100V,n1011011111110101V⟩

def n1011011111110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3552),(2016,2032)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111110110W : Witness := #[(4,95148004994),(7,269901330004),(8,269901330004),(9,365049334998)]
def n1011011111110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111110110W
theorem n1011011111110110V : n1011011111110110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111110110B) n1011011111110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-214319000000,857276000000,-1714552000000,2143190000000,-1714552000000,857276000000,-244936000000,30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-61234000000,183702000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[625953491391031278000,7075751260266234000000,-74372121186592212000000,228942656497579232000000,-358246614360397422000000,390825020057355868000000,-271746036912228592000000,103561510028677934000000,-13138121186592212000000,-2913146468901298000000,0,0,0,0,0,5811892054609558320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111110110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111111101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3544),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111101110W : Witness := #[(0,196523259616),(4,232356338704),(5,169382031488),(7,169382031488),(9,232356338704)]
def n10110111111101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111111101110W
theorem n10110111111101110V : n10110111111101110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111111101110B) n10110111111101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,214319000000,30617000000,-612340000000,887893000000,-612340000000,214319000000,-30617000000,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-61234000000,214319000000,-306170000000,214319000000,-61234000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111111101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[4509993251320112000,2220708427245589120000,-10371939316136192000000,3856168728064544000000,29187733584376304000000,-9042138386132640000000,-53921015006659344000000,79252579862971104000000,-53921015006659344000000,22073679562275936000000,-5185969658068096000000,0,0,0,0,3699308091492191360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111111101110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111111101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3544,3552),(2032,2040)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111011110W : Witness := #[(4,87652476676),(7,274898348883),(8,274898348883),(9,362550825559)]
def n101101111111011110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111111011110W
theorem n101101111111011110V : n101101111111011110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111011110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111111011110B) n101101111111011110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-244936000000,1102212000000,-2571828000000,3857742000000,-3857742000000,2571828000000,-1102212000000,275553000000,-30617000000,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,61234000000,0,-91851000000,91851000000,-30617000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111111011110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[724140262632637012000,7027322651810097000000,-84165627477508110000000,299947007928056569000000,-600259610968696673000000,881055432635446063000000,-912038027748060215000000,656491894324563258000000,-327880352049698094000000,109049720608177008000000,-19516781373890714000000,0,0,0,0,5772113685592749560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111111011110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111111011110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3544,3552),(2040,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111011111W : Witness := #[(0,197679768553),(4,234152776972),(5,167007338752),(7,167007338752),(9,234152776972)]
def n101101111111011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111111011111W
theorem n101101111111011111V : n101101111111011111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111111011111B) n101101111111011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,61234000000,30617000000,-183702000000,183702000000,-61234000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111111011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[522826784897726000,2167771659471463480000,-10226527381139968000000,-1001679926606504000000,64416636095428052000000,-109434329383951404000000,91037066503653208000000,-23510526570868180000000,-37901069744740360000000,43014333435310344000000,-14338111145103448000000,0,0,0,0,3727908897726896480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111111011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111111011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111111101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3544,3552),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111111011110T n101101111111011111T
theorem n10110111111101111V : n10110111111101111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111101111B := by
  change _ ∧ n101101111111011110T.valid _ _ (n10110111111101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111011111T.valid _ _ (n10110111111101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111111011110B := by funext i; fin_cases i <;> rfl
  have R : n10110111111101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111111011110V,n101101111111011111V⟩

def n1011011111110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3552),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111111101110T n10110111111101111T
theorem n1011011111110111V : n1011011111110111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111110111B := by
  change _ ∧ n10110111111101110T.valid _ _ (n1011011111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111101111T.valid _ _ (n1011011111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111111101110B := by funext i; fin_cases i <;> rfl
  have R : n1011011111110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111111101110V,n10110111111101111V⟩

def n101101111111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3552),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011111110110T n1011011111110111T
theorem n101101111111011V : n101101111111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111011B := by
  change _ ∧ n1011011111110110T.valid _ _ (n101101111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111110111T.valid _ _ (n101101111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011111110110B := by funext i; fin_cases i <;> rfl
  have R : n101101111111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111110110V,n1011011111110111V⟩

def n10110111111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3552),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101111111010T n101101111111011T
theorem n10110111111101V : n10110111111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111101B := by
  change _ ∧ n101101111111010T.valid _ _ (n10110111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111011T.valid _ _ (n10110111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101111111010B := by funext i; fin_cases i <;> rfl
  have R : n10110111111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111111010V,n101101111111011V⟩

def n1011011111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3552),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111111100T n10110111111101T
theorem n1011011111110V : n1011011111110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111110B := by
  change _ ∧ n10110111111100T.valid _ _ (n1011011111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111101T.valid _ _ (n1011011111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111111100B := by funext i; fin_cases i <;> rfl
  have R : n1011011111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111111100V,n10110111111101V⟩

end HTTrees.Section8.CertJ5R6
