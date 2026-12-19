module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110000W : Witness := #[(1,132621494877),(2,2654425191),(7,288241359977),(8,288241359977),(9,288241359977)]
def n101101110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110000W
theorem n101101110000V : n101101110000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n101101110000B) n101101110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n101101110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[44969023819895405060,9615949253069300131980,-52869243774422007000000,79425771465742281000000,-8825085718415809000000,-26475257155247427000000,8825085718415809000000,0,0,0,0,0,0,0,0,5969605158516917740000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n101101110001W : Witness := #[(4,103972553659),(7,264018297561),(8,264018297561),(9,367990851220)]
def n101101110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110001W
theorem n101101110001V : n101101110001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n101101110001B) n101101110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n101101110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[570840603875266590000,7132766669197260000000,-59767465190353562000000,137168361623265070000000,-140351689298642673000000,124184792865792399000000,-77400896432911508000000,19350224108227877000000,0,0,0,0,0,0,0,5858723463737424800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n10110111000V : n10110111000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111000B := by
  change _ ∧ n101101110000T.valid _ _ (n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110001T.valid _ _ (n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110000B := by funext i; fin_cases i <;> rfl
  have R : n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110000V,n101101110001V⟩

def n10110111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111001W : Witness := #[(4,118345553308),(7,254436297795),(8,254436297795),(9,372781851103)]
def n10110111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111001W
theorem n10110111001V : n10110111001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110111001B) n10110111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[390924328998964080000,7225630619929449000000,-46740456777537090000000,58697223231085084000000,52357314833816833000000,-106344543222615995000000,57067309676102755000000,-11413461935220551000000,0,0,0,0,0,0,0,5935000206314686520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n1011011100V : n1011011100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011100B := by
  change _ ∧ n10110111000T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111001T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111000B := by funext i; fin_cases i <;> rfl
  have R : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111000V,n10110111001V⟩

end HTTrees.Section8.CertJ5R4
