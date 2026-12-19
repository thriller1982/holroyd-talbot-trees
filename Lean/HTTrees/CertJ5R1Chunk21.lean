module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101110010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1280,1344)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010000W : Witness := #[(1,128118901023),(2,22111013311),(7,283256695222),(8,283256695222),(9,283256695222)]
def n101110010000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110010000W
theorem n101110010000V : n101110010000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110010000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101110010000B) n101110010000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101110010000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[70411386298443096940,9150545603810721425580,-51357848531128957000000,86724702376119740000000,-52034821425671844000000,52034821425671844000000,-52034821425671844000000,17344940475223948000000,0,0,0,0,0,0,0,5843374097049431420000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110010000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1344,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010001W : Witness := #[(4,116662165331),(7,255558556446),(8,255558556446),(9,372220721777)]
def n101110010001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110010001W
theorem n101110010001V : n101110010001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110010001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101110010001B) n101110010001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,61234000000,153085000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101110010001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[519151767208149120000,7214754250203591000000,-42694027129475137000000,38441436322707182000000,80454718161353591000000,-110390972870524863000000,41332536547817681000000,-3571845515939227000000,0,0,0,0,0,0,0,5926066556096132680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110010001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110010000T n101110010001T
theorem n10111001000V : n10111001000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111001000B := by
  change _ ∧ n101110010000T.valid _ _ (n10111001000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110010001T.valid _ _ (n10111001000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110010000B := by funext i; fin_cases i <;> rfl
  have R : n10111001000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010000V,n101110010001V⟩

def n10111001001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001001W : Witness := #[(4,130619198624),(7,246253867584),(8,246253867584),(9,376873066208)]
def n10111001001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001001W
theorem n10111001001V : n10111001001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111001001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10111001001B) n10111001001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,61234000000,153085000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10111001001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[357262091011092480000,7304930642309664000000,-41696941323367648000000,30617000000000000000000,110470495987186976000000,-156625386659548320000000,72772722668090336000000,-11538722668090336000000,0,0,0,0,0,0,0,6000135787406974720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111001000T n10111001001T
theorem n1011100100V : n1011100100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011100100B := by
  change _ ∧ n10111001000T.valid _ _ (n1011100100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001001T.valid _ _ (n1011100100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001000B := by funext i; fin_cases i <;> rfl
  have R : n1011100100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001000V,n10111001001V⟩

end HTTrees.Section8.CertJ5R1
