module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101100W : Witness := #[(4,49929935368),(6,300046709755),(8,300046709755),(9,349976645123)]
def n1011101100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101100W
theorem n1011101100V : n1011101100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011101100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011101100B) n1011101100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011101100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1293188689944586360000,-933087982138712400000,-19901765056299726000000,33674409662354729000000,24502180675382393000000,-36746120450275340000000,9186530112568835000000,0,0,0,0,0,0,0,0,5571922170740063320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101101W : Witness := #[(4,63583758704),(6,290944160864),(8,290944160864),(9,354527919568)]
def n1011101101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101101W
theorem n1011101101V : n1011101101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011101101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011101101B) n1011101101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011101101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1134815990507694080000,-610768728478849920000,-17815674746346176000000,26723512119519264000000,34510487880480736000000,-43418325253653824000000,10854581313413456000000,0,0,0,0,0,0,0,0,5644382282974997120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101100T n1011101101T
theorem n101110110V : n101110110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110110B := by
  change _ ∧ n1011101100T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101101T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101100B := by funext i; fin_cases i <;> rfl
  have R : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101100V,n1011101101V⟩

def n101110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110111W : Witness := #[(0,360924033920),(4,319537983040),(9,319537983040)]
def n101110111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110111W
theorem n101110111V : n101110111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101110111B) n101110111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101110111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1490444138015348480000,-4856806421264320000000,-9783294426735680000000,48916472133678400000000,-48916472133678400000000,29349883280207040000000,-9783294426735680000000,0,0,0,0,0,0,0,0,5087313101902553600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110110T n101110111T
theorem n10111011V : n10111011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111011B := by
  change _ ∧ n101110110T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110111T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110110B := by funext i; fin_cases i <;> rfl
  have R : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110V,n101110111V⟩

end HTTrees.Section8.CertJ5R1
