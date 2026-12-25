module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000W : Witness := #[(0,639836977),(2,404809427282),(5,297275367870),(7,297275367870)]
def n1110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110000W
theorem n1110000V : n1110000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1110000B) n1110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[7091539718380858000,1455891754411336045960,-5809309641058586000000,0,18203359876151580000000,-9101679938075790000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001000000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3360),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000000W : Witness := #[(0,51360339336),(2,281729275760),(4,64397715002),(5,269057477450),(7,269057477450),(9,64397715002)]
def n1110001000000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001000000W
theorem n1110001000000V : n1110001000000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1110001000000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1110001000000B) n1110001000000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1110001000000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[4284312685616964000,2015916131757222472800,-9821425178445614000000,9858324201081170000000,8588806213308364000000,-14503800733957066000000,24713198361259950000000,-24713198361259950000000,8237732787086650000000,0,0,0,0,0,0,1025265716912441680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001000000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001000000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001000001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3360,3392),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000001W : Witness := #[(0,180936402234),(4,225688947887),(5,183842850996),(7,183842850996),(9,225688947887)]
def n1110001000001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001000001W
theorem n1110001000001V : n1110001000001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1110001000001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1110001000001B) n1110001000001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,336787000000,-581723000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1110001000001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[25415314522640706000,2718613482267070080000,-11257433137889064000000,-6909918517456279000000,81637820260963601000000,-120031018693780237000000,86762628055010589000000,-35830794535793142000000,6909918517456279000000,0,0,0,0,0,0,3593157629077265080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001000001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001000001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110001000000T n1110001000001T
theorem n111000100000V : n111000100000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n111000100000B := by
  change _ ∧ n1110001000000T.valid _ _ (n111000100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001000001T.valid _ _ (n111000100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110001000000B := by funext i; fin_cases i <;> rfl
  have R : n111000100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000000V,n1110001000001V⟩

def n111000100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(2112,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100001W : Witness := #[(0,222234224607),(4,266469391608),(5,122413496088),(7,122413496088),(9,266469391608)]
def n111000100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000100001W
theorem n111000100001V : n111000100001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n111000100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n111000100001B) n111000100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,612340000000,-734808000000,489872000000,-183702000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n111000100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[125367274351823958000,9105398792318625240000,-64605321559487544000000,163169867257242720000000,-192055906698964968000000,138031761825246768000000,-60194762206351704000000,11906427372588432000000,0,0,0,0,0,0,0,4242416548688310720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000100001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000100000T n111000100001T
theorem n11100010000V : n11100010000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n11100010000B := by
  change _ ∧ n111000100000T.valid _ _ (n11100010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000100001T.valid _ _ (n11100010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000100000B := by funext i; fin_cases i <;> rfl
  have R : n11100010000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100000V,n111000100001V⟩

def n11100010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010001W : Witness := #[(0,185428319852),(4,232278964662),(5,175006875412),(7,175006875412),(9,232278964662)]
def n11100010001T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010001W
theorem n11100010001V : n11100010001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n11100010001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n11100010001B) n11100010001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n11100010001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[17386676354864228000,2522152301232412760000,-10716371008978408000000,-5358185504489204000000,69461037888784744000000,-85437907567464902000000,40916610809771474000000,-7111685061056454000000,0,0,0,0,0,0,0,3698076231749356080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010000T n11100010001T
theorem n1110001000V : n1110001000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1110001000B := by
  change _ ∧ n11100010000T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010001T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010000B := by funext i; fin_cases i <;> rfl
  have R : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010000V,n11100010001V⟩

def n1110001001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001W : Witness := #[(0,320940260808),(4,339529869596),(9,339529869596)]
def n1110001001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001001W
theorem n1110001001V : n1110001001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1110001001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1110001001B) n1110001001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,459255000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1110001001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[578402372720377992000,7150265514641464000000,-62372316104524392000000,155930790261310980000000,-145535404243890248000000,62372316104524392000000,-10395386017420732000000,0,0,0,0,0,0,0,0,5405600729058780640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110001000T n1110001001T
theorem n111000100V : n111000100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n111000100B := by
  change _ ∧ n1110001000T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001001T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001000B := by funext i; fin_cases i <;> rfl
  have R : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000V,n1110001001V⟩

def n111000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101W : Witness := #[(0,369128647655),(4,315435676172),(9,315435676172)]
def n111000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101W
theorem n111000101V : n111000101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n111000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n111000101B) n111000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n111000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1323869440801440590000,-5187522094011259000000,0,9657694097358124000000,19315388194716248000000,-28973082292074372000000,9657694097358124000000,0,0,0,0,0,0,0,0,5022000930626224480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000100T n111000101T
theorem n11100010V : n11100010T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n11100010B := by
  change _ ∧ n111000100T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100V,n111000101V⟩

def n11100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011W : Witness := #[(0,319309822380),(4,340345088810),(9,340345088810)]
def n11100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100011W
theorem n11100011V : n11100011T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n11100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n11100011B) n11100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-153085000000,336787000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n11100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[553179736435420620000,7240945608691540000000,-52101727920478850000000,114623801425053470000000,-83362764672766160000000,20840691168191540000000,0,0,0,0,0,0,0,0,0,5418579703729800400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100010T n11100011T
theorem n1110001V : n1110001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1110001B := by
  change _ ∧ n11100010T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100011T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100010B := by funext i; fin_cases i <;> rfl
  have R : n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010V,n11100011V⟩

def n111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110000T n1110001T
theorem n111000V : n111000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n111000B := by
  change _ ∧ n1110000T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110000B := by funext i; fin_cases i <;> rfl
  have R : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000V,n1110001V⟩

def n111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001W : Witness := #[(0,378051579091),(4,310974210454),(9,310974210454)]
def n111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n111001W
theorem n111001V : n111001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n111001B) n111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1461905842753713754000,-5547192075799265000000,0,19042194802940236000000,-9521097401470118000000,0,0,0,0,0,0,0,0,0,0,4950970648764461360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n11100V : n11100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n11100B := by
  change _ ∧ n111000T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111001T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000B := by funext i; fin_cases i <;> rfl
  have R : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000V,n111001V⟩

def n11101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101W : Witness := #[(0,378051579091),(4,310974210454),(9,310974210454)]
def n11101T : GridCover (Fin System.j5.ncut) Witness := .leaf n11101W
theorem n11101V : n11101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n11101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n11101B) n11101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n11101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1461905842753713754000,-5547192075799265000000,0,19042194802940236000000,-9521097401470118000000,0,0,0,0,0,0,0,0,0,0,4950970648764461360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1110V : n1110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

end HTTrees.Section8.CertJ5R4
