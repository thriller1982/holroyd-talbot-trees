module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110000W : Witness := #[(4,113423542349),(7,257717638434),(8,257717638434),(9,371141180783)]
def n101101110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110000W
theorem n101101110000V : n101101110000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101110000B) n101101110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[521990144213411150000,7193829507116889000000,-50815934211702001000000,84905622807801334000000,-14835918128132444000000,-23671622807801334000000,7890540935933778000000,0,0,0,0,0,0,0,0,5908879356657217720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110001W : Witness := #[(4,115220411217),(7,256519725855),(8,256519725855),(9,371740137072)]
def n101101110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110001W
theorem n101101110001V : n101101110001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101110001B) n101101110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[500597851329523950000,7205439076866576000000,-58504754455748634000000,135446483348692470000000,-138974186678923359000000,123266457785918289000000,-76941728892943836000000,19235432223235959000000,0,0,0,0,0,0,0,5918415243901380480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110000T n101101110001T
theorem n10110111000V : n10110111000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110111000B := by
  change _ ∧ n101101110000T.valid _ _ (n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110001T.valid _ _ (n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110000B := by funext i; fin_cases i <;> rfl
  have R : n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110000V,n101101110001V⟩

def n10110111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111001W : Witness := #[(4,130085477872),(7,246609681419),(8,246609681419),(9,376695159291)]
def n10110111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111001W
theorem n10110111001V : n10110111001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10110111001B) n10110111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10110111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[323624525534386200000,7301482272537453000000,-45302691696033138000000,56420761852037160000000,54513962456072761000000,-107782308304119947000000,57666378460062735000000,-11533275692012547000000,0,0,0,0,0,0,0,5997303359846524440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111000T n10110111001T
theorem n1011011100V : n1011011100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011011100B := by
  change _ ∧ n10110111000T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111001T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111000B := by funext i; fin_cases i <;> rfl
  have R : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111000V,n10110111001V⟩

def n10110111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111010W : Witness := #[(0,172945483498),(4,234135749901),(5,179391508350),(7,179391508350),(9,234135749901)]
def n10110111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111010W
theorem n10110111010V : n10110111010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10110111010B) n10110111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10110111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[6116108879896642000,2895647196488863750000,-18153393877022817000000,35842671273594585000000,-30350241462442635000000,32490462386460651000000,-23645823688174767000000,5492429811151950000000,0,0,0,0,0,0,0,3727637812453836840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111011W : Witness := #[(0,354550657152),(4,322724671424),(9,322724671424)]
def n10110111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111011W
theorem n10110111011V : n10110111011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10110111011B) n10110111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,153085000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10110111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1295967354291982208000,-4599905163811392000000,0,0,49404306324943040000000,-69166028854920256000000,39523445059954432000000,-9880861264988608000000,0,0,0,0,0,0,0,5138047857794076160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111010T n10110111011T
theorem n1011011101V : n1011011101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011011101B := by
  change _ ∧ n10110111010T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111011T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111010B := by funext i; fin_cases i <;> rfl
  have R : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111010V,n10110111011V⟩

def n101101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011100T n1011011101T
theorem n101101110V : n101101110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101110B := by
  change _ ∧ n1011011100T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011100B := by funext i; fin_cases i <;> rfl
  have R : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011100V,n1011011101V⟩

def n101101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111W : Witness := #[(0,348576236557),(4,325711881722),(9,325711881722)]
def n101101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111W
theorem n101101111V : n101101111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101111B) n101101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1205373158174332878000,-4359085231248143000000,0,0,39889282730729896000000,-39889282730729896000000,9972320682682474000000,0,0,0,0,0,0,0,0,5185606754994886480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101110T n101101111T
theorem n10110111V : n10110111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110111B := by
  change _ ∧ n101101110T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101110B := by funext i; fin_cases i <;> rfl
  have R : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110V,n101101111V⟩

end HTTrees.Section8.CertJ5R2
