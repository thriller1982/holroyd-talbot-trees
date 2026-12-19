module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110000W : Witness := #[(4,131748826492),(7,245500782338),(8,245500782338),(9,377249608831)]
def n1011110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110000W
theorem n1011110000V : n1011110000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011110000B) n1011110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[344159371693278840000,7312229167971273000000,-49132738537791457000000,76266994905685092000000,6965487264212730000000,-45098984717055276000000,15032994905685092000000,0,0,0,0,0,0,0,0,6006130662260938040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110000W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110001W : Witness := #[(0,348576236557),(4,325711881722),(9,325711881722)]
def n1011110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110001W
theorem n1011110001V : n1011110001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011110001B) n1011110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1305096365001157618000,-4359085231248143000000,0,0,39889282730729896000000,-39889282730729896000000,9972320682682474000000,0,0,0,0,0,0,0,0,5185606754994886480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110000T n1011110001T
theorem n101111000V : n101111000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101111000B := by
  change _ ∧ n1011110000T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110001T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110000B := by funext i; fin_cases i <;> rfl
  have R : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110000V,n1011110001V⟩

def n101111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001W : Witness := #[(0,348576236557),(4,325711881722),(9,325711881722)]
def n101111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111001W
theorem n101111001V : n101111001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101111001B) n101111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1305096365001157618000,-4359085231248143000000,0,0,39889282730729896000000,-39889282730729896000000,9972320682682474000000,0,0,0,0,0,0,0,0,5185606754994886480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111000T n101111001T
theorem n10111100V : n10111100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111100B := by
  change _ ∧ n101111000T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111001T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111000B := by funext i; fin_cases i <;> rfl
  have R : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111000V,n101111001V⟩

def n10111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101W : Witness := #[(0,351427836361),(4,324286081820),(9,324286081820)]
def n10111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101W
theorem n10111101V : n10111101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10111101B) n10111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1347900571909481194000,-4474028941947677000000,0,9928666967082940000000,9928666967082940000000,-9928666967082940000000,0,0,0,0,0,0,0,0,0,5162906822883128800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111100T n10111101T
theorem n1011110V : n1011110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011110B := by
  change _ ∧ n10111100T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111101T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111100B := by funext i; fin_cases i <;> rfl
  have R : n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100V,n10111101V⟩

end HTTrees.Section8.CertJ5R1
