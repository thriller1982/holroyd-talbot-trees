module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1536,1600)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100000W : Witness := #[(1,128118901023),(2,22111013311),(7,283256695222),(8,283256695222),(9,283256695222)]
def n101101100000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101100000W
theorem n101101100000V : n101101100000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101100000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101100000B) n101101100000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101101100000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[70411386298443096940,9150545603810721425580,-51357848531128957000000,86724702376119740000000,-52034821425671844000000,52034821425671844000000,-52034821425671844000000,17344940475223948000000,0,0,0,0,0,0,0,5843374097049431420000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101100000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101100000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1600,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100001W : Witness := #[(4,116662165331),(7,255558556446),(8,255558556446),(9,372220721777)]
def n101101100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101100001W
theorem n101101100001V : n101101100001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101100001B) n101101100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,61234000000,153085000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101101100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[519151767208149120000,7214754250203591000000,-42694027129475137000000,38441436322707182000000,80454718161353591000000,-110390972870524863000000,41332536547817681000000,-3571845515939227000000,0,0,0,0,0,0,0,5926066556096132680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101100001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101100000T n101101100001T
theorem n10110110000V : n10110110000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110110000B := by
  change _ ∧ n101101100000T.valid _ _ (n10110110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101100001T.valid _ _ (n10110110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101100000B := by funext i; fin_cases i <;> rfl
  have R : n10110110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101100000V,n101101100001V⟩

def n10110110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110001W : Witness := #[(4,130619198624),(7,246253867584),(8,246253867584),(9,376873066208)]
def n10110110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110001W
theorem n10110110001V : n10110110001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110110001B) n10110110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,61234000000,153085000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[357262091011092480000,7304930642309664000000,-41696941323367648000000,30617000000000000000000,110470495987186976000000,-156625386659548320000000,72772722668090336000000,-11538722668090336000000,0,0,0,0,0,0,0,6000135787406974720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110110000T n10110110001T
theorem n1011011000V : n1011011000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011011000B := by
  change _ ∧ n10110110000T.valid _ _ (n1011011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110001T.valid _ _ (n1011011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110000B := by funext i; fin_cases i <;> rfl
  have R : n1011011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110000V,n10110110001V⟩

end HTTrees.Section8.CertJ5R1
