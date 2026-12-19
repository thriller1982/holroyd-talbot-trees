module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000W : Witness := #[(1,214900481742),(2,226787494287),(3,186104007990),(7,186104007990),(8,186104007990)]
def n10111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111000W
theorem n10111000V : n10111000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111000B) n10111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[127383957468860504760,3887870404934082274860,-21546179350564071000000,34187678475778980000000,-11395892825259660000000,0,0,0,0,0,0,0,0,0,0,2237066736828236760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010W : Witness := #[(1,219692339953),(2,226181132198),(3,184708842616),(7,184708842616),(8,184708842616)]
def n101110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110010W
theorem n101110010V : n101110010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101110010B) n101110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[50433042614101392340,4041779631058940688440,-21351165447364194000000,28276153171870360000000,5655230634374072000000,-16965691903122216000000,5655230634374072000000,0,0,0,0,0,0,0,0,2286948926595940340000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110W : Witness := #[(1,219692339953),(2,226181132198),(3,184708842616),(7,184708842616),(8,184708842616)]
def n1011100110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011100110W
theorem n1011100110V : n1011100110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011100110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011100110B) n1011100110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011100110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[50433042614101392340,4041779631058940688440,-21351165447364194000000,28276153171870360000000,5655230634374072000000,-16965691903122216000000,5655230634374072000000,0,0,0,0,0,0,0,0,2286948926595940340000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011100110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011100110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001110W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10111001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001110W
theorem n10111001110V : n10111001110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111001110B) n10111001110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111001110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001111W : Witness := #[(4,122635952647),(7,251576031568),(8,251576031568),(9,374211984216)]
def n10111001111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001111W
theorem n10111001111V : n10111001111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111001111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111001111B) n10111001111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,91851000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111001111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[299671133488536480000,7253350890058728000000,-46215020151104736000000,69322530226657104000000,-4140771830363464000000,-3754744962223816000000,-22914496641482544000000,11457248320741272000000,0,0,0,0,0,0,0,5957769126785461440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001111W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111001110T n10111001111T
theorem n1011100111V : n1011100111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011100111B := by
  change _ ∧ n10111001110T.valid _ _ (n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001111T.valid _ _ (n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001110B := by funext i; fin_cases i <;> rfl
  have R : n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001110V,n10111001111V⟩

def n101110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100110T n1011100111T
theorem n101110011V : n101110011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101110011B := by
  change _ ∧ n1011100110T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100111T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100110B := by funext i; fin_cases i <;> rfl
  have R : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110V,n1011100111V⟩

def n10111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110010T n101110011T
theorem n10111001V : n10111001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111001B := by
  change _ ∧ n101110010T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110011T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110010B := by funext i; fin_cases i <;> rfl
  have R : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010V,n101110011V⟩

def n1011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111000T n10111001T
theorem n1011100V : n1011100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011100B := by
  change _ ∧ n10111000T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111000B := by funext i; fin_cases i <;> rfl
  have R : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111000V,n10111001V⟩

end HTTrees.Section8.CertJ5R5
