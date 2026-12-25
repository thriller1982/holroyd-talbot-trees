module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100W : Witness := #[(1,219692339953),(2,226181132198),(3,184708842616),(7,184708842616),(8,184708842616)]
def n101101100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101100W
theorem n101101100V : n101101100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101100B) n101101100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[50433042614101392340,4041779631058940688440,-21351165447364194000000,28276153171870360000000,5655230634374072000000,-16965691903122216000000,5655230634374072000000,0,0,0,0,0,0,0,0,2286948926595940340000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011010W : Witness := #[(1,219692339953),(2,226181132198),(3,184708842616),(7,184708842616),(8,184708842616)]
def n1011011010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011010W
theorem n1011011010V : n1011011010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011011010B) n1011011010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011011010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[50433042614101392340,4041779631058940688440,-21351165447364194000000,28276153171870360000000,5655230634374072000000,-16965691903122216000000,5655230634374072000000,0,0,0,0,0,0,0,0,2286948926595940340000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110110W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10110110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110110W
theorem n10110110110V : n10110110110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110110110B) n10110110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110111W : Witness := #[(4,122635952647),(7,251576031568),(8,251576031568),(9,374211984216)]
def n10110110111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110111W
theorem n10110110111V : n10110110111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110110111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110110111B) n10110110111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,91851000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110110111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[299671133488536480000,7253350890058728000000,-46215020151104736000000,69322530226657104000000,-4140771830363464000000,-3754744962223816000000,-22914496641482544000000,11457248320741272000000,0,0,0,0,0,0,0,5957769126785461440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110111W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110110110T n10110110111T
theorem n1011011011V : n1011011011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011011B := by
  change _ ∧ n10110110110T.valid _ _ (n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110111T.valid _ _ (n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110110B := by funext i; fin_cases i <;> rfl
  have R : n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110110V,n10110110111V⟩

def n101101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011010T n1011011011T
theorem n101101101V : n101101101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101101B := by
  change _ ∧ n1011011010T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011011T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011010B := by funext i; fin_cases i <;> rfl
  have R : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011010V,n1011011011V⟩

def n10110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101100T n101101101T
theorem n10110110V : n10110110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110110B := by
  change _ ∧ n101101100T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101101T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101100B := by funext i; fin_cases i <;> rfl
  have R : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101100V,n101101101V⟩

end HTTrees.Section8.CertJ5R5
