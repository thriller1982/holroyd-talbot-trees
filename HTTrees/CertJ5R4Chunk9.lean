module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111100W : Witness := #[(4,128829424986),(7,247447050010),(8,247447050010),(9,376276474995)]
def n10110111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111100W
theorem n10110111100V : n10110111100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110111100B) n10110111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[259690822792624860000,7293366914828085000000,-45456517980937020000000,60608690641249360000000,38505741009531490000000,-83962258990468510000000,41824802155546595000000,-7576086330156170000000,0,0,0,0,0,0,0,5990637554159395800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111101W : Witness := #[(4,119317857374),(7,253788095084),(8,253788095084),(9,373105952458)]
def n10110111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111101W
theorem n10110111101V : n10110111101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110111101B) n10110111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[378753360523299740000,7231912676493414000000,-54391610750307796000000,112436376339835350000000,-85472531179055108000000,61697920428747312000000,-42040384946406586000000,11423384946406586000000,0,0,0,0,0,0,0,5940160172131424720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111100T n10110111101T
theorem n1011011110V : n1011011110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011110B := by
  change _ ∧ n10110111100T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111101T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111100B := by funext i; fin_cases i <;> rfl
  have R : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111100V,n10110111101V⟩

def n1011011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111W : Witness := #[(0,358085635579),(4,320957182211),(9,320957182211)]
def n1011011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111W
theorem n1011011111V : n1011011111T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011011111B) n1011011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1153035711471771076000,-4742394841726430000000,0,9826746047754187000000,9826746047754187000000,-9826746047754187000000,0,0,0,0,0,0,0,0,0,5109907944832177240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011110T n1011011111T
theorem n101101111V : n101101111T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101111B := by
  change _ ∧ n1011011110T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011110B := by funext i; fin_cases i <;> rfl
  have R : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011110V,n1011011111V⟩

end HTTrees.Section8.CertJ5R4
