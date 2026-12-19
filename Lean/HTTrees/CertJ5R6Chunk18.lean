module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101110111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4032),(1280,1344)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110111000W : Witness := #[(1,35478343709),(6,321507218764),(8,321507218764),(9,321507218764)]
def n101110111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110111000W
theorem n101110111000V : n101110111000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110111000B) n101110111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-183702000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1384814075206843310020,-1639648859735558080000,-19687173033794776000000,49217932584486940000000,-39374346067589552000000,49217932584486940000000,-39374346067589552000000,9843586516897388000000,0,0,0,0,0,0,0,5487986741561715780000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110111000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4032),(1344,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110111001W : Witness := #[(4,40494513324),(6,306336991117),(8,306336991117),(9,346831504441)]
def n101110111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110111001W
theorem n101110111001V : n101110111001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101110111001B) n101110111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-183702000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,153085000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101110111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1341880328883492988000,-1812363837316658990000,-9379119657029189000000,-9379119657029189000000,99990299142496430000000,-111849059828407435000000,51854880342909577000000,-10618940171470097000000,0,0,0,0,0,0,0,5521848889164450440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110111001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4032),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110111000T n101110111001T
theorem n10111011100V : n10111011100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111011100B := by
  change _ ∧ n101110111000T.valid _ _ (n10111011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110111001T.valid _ _ (n10111011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110111000B := by funext i; fin_cases i <;> rfl
  have R : n10111011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110111000V,n101110111001V⟩

def n10111011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(4032,4096),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011101W : Witness := #[(1,29359500740),(6,323546833087),(8,323546833087),(9,323546833087)]
def n10111011101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111011101W
theorem n10111011101V : n10111011101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111011101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111011101B) n10111011101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111011101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1468895051740539197200,-1844282283766556890000,-19812066777249358000000,39624133554498716000000,9906033388624679000000,-39624133554498716000000,29718100165874037000000,-9906033388624679000000,0,0,0,0,0,0,0,5456763305698070280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111011101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111011100T n10111011101T
theorem n1011101110V : n1011101110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011101110B := by
  change _ ∧ n10111011100T.valid _ _ (n1011101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011101T.valid _ _ (n1011101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111011100B := by funext i; fin_cases i <;> rfl
  have R : n1011101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111011100V,n10111011101V⟩

def n1011101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101111W : Witness := #[(4,43227960292),(6,304514693139),(8,304514693139),(9,347742653431)]
def n1011101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101111W
theorem n1011101111V : n1011101111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011101111B) n1011101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1306073869254706804000,-1743931135998381330000,-18646652719673526000000,38616815899607216000000,1323510460260164000000,-10646836820096927000000,0,0,0,0,0,0,0,0,0,5536355146450402040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101110T n1011101111T
theorem n101110111V : n101110111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110111B := by
  change _ ∧ n1011101110T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101111T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101110B := by funext i; fin_cases i <;> rfl
  have R : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101110V,n1011101111V⟩

end HTTrees.Section8.CertJ5R6
