module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011010W : Witness := #[(4,123518603878),(7,250987597415),(8,250987597415),(9,374506201293)]
def n101101011010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011010W
theorem n101101011010V : n101101011010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101011010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101011010B) n101101011010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,61234000000,-183702000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101101011010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[439622930892381560000,7259053699662219000000,-49888692715263056000000,72821205445238618000000,38301487270085672000000,-114904461810257016000000,76602974540171344000000,-19150743635042836000000,0,0,0,0,0,0,0,5962453309793646120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011011W : Witness := #[(4,113854470429),(7,257430353047),(8,257430353047),(9,371284823476)]
def n101101011011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011011W
theorem n101101011011V : n101101011011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101011011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101011011B) n101101011011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101101011011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[551718632169827080000,7196613733435308000000,-58658098155804686000000,124287960953858758000000,-85789215834649376000000,31526980476959996000000,-7881745119239999000000,0,0,0,0,0,0,0,0,5911166268989639840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011010T n101101011011T
theorem n10110101101V : n10110101101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110101101B := by
  change _ ∧ n101101011010T.valid _ _ (n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011011T.valid _ _ (n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011010B := by funext i; fin_cases i <;> rfl
  have R : n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011010V,n101101011011V⟩

end HTTrees.Section8.CertJ5R1
