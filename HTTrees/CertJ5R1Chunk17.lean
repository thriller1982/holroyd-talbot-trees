module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111000W : Witness := #[(4,118839940396),(7,254106706403),(8,254106706403),(9,372946646799)]
def n10110111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111000W
theorem n10110111000V : n10110111000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110111000B) n10110111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[493891434824076920000,7228824854905017000000,-58098417664688889000000,123473880239586442000000,-92856880239555825000000,54459895209584557000000,-31119940119762604000000,7779985029940651000000,0,0,0,0,0,0,0,5937623892223391160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111001W : Witness := #[(4,141084892715),(7,239276738190),(8,239276738190),(9,380361630905)]
def n10110111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111001W
theorem n10110111001V : n10110111001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110111001B) n10110111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[235868970281116800000,7372549491831615000000,-43955615358979380000000,54287890985050685000000,56534576961530930000000,-109129384641020620000000,58227660267091925000000,-11645532053418385000000,0,0,0,0,0,0,0,6055676667777560200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011011100V : n1011011100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011011100B := by
  change _ ∧ n10110111000T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111001T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111000B := by funext i; fin_cases i <;> rfl
  have R : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111000V,n10110111001V⟩

def n1011011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101W : Witness := #[(0,360924033920),(4,319537983040),(9,319537983040)]
def n1011011101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101W
theorem n1011011101V : n1011011101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011011101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011011101B) n1011011101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011011101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1490444138015348480000,-4856806421264320000000,-9783294426735680000000,48916472133678400000000,-48916472133678400000000,29349883280207040000000,-9783294426735680000000,0,0,0,0,0,0,0,0,5087313101902553600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011100T n1011011101T
theorem n101101110V : n101101110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101110B := by
  change _ ∧ n1011011100T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011100B := by funext i; fin_cases i <;> rfl
  have R : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011100V,n1011011101V⟩

def n101101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111W : Witness := #[(0,348576236557),(4,325711881722),(9,325711881722)]
def n101101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111W
theorem n101101111V : n101101111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101111B) n101101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1305096365001157618000,-4359085231248143000000,0,0,39889282730729896000000,-39889282730729896000000,9972320682682474000000,0,0,0,0,0,0,0,0,5185606754994886480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n10110111V : n10110111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110111B := by
  change _ ∧ n101101110T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101110B := by funext i; fin_cases i <;> rfl
  have R : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110V,n101101111V⟩

end HTTrees.Section8.CertJ5R1
