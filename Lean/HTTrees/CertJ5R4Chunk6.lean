module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011000W : Witness := #[(1,203491360657),(2,258584887984),(3,179307917120),(7,179307917120),(8,179307917120)]
def n1011011000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011000W
theorem n1011011000V : n1011011000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011011000B) n1011011000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011011000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[110104273766015253460,3161154517053029419520,-14042388478446032000000,5489870498463040000000,38429093489241280000000,-38429093489241280000000,10979740996926080000000,0,0,0,0,0,0,0,0,2118300296340025460000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110010W : Witness := #[(1,215363564293),(2,231555268928),(3,184360388926),(7,184360388926),(8,184360388926)]
def n10110110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110010W
theorem n10110110010V : n10110110010T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110110010B) n10110110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[40351355880076277540,3845459951883954827840,-21133282469968134000000,33867372166484052000000,-16933686083242026000000,16933686083242026000000,-16933686083242026000000,5644562027747342000000,0,0,0,0,0,0,0,2241887324305985540000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110011W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10110110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110011W
theorem n10110110011V : n10110110011T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110110011B) n10110110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-61234000000,336787000000,-398021000000,183702000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110011W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110110010T n10110110011T
theorem n1011011001V : n1011011001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011001B := by
  change _ ∧ n10110110010T.valid _ _ (n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110011T.valid _ _ (n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110010B := by funext i; fin_cases i <;> rfl
  have R : n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110010V,n10110110011V⟩

def n101101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011000T n1011011001T
theorem n101101100V : n101101100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101100B := by
  change _ ∧ n1011011000T.valid _ _ (n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011001T.valid _ _ (n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011000B := by funext i; fin_cases i <;> rfl
  have R : n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011000V,n1011011001V⟩

def n10110110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110100W : Witness := #[(1,207679463199),(2,253407987559),(3,179637516414),(7,179637516414),(8,179637516414)]
def n10110110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110100W
theorem n10110110100V : n10110110100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110110100B) n10110110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[65037759535893362220,3350826212388080563020,-14241255005095849000000,0,60499580240521818000000,-71499503920616694000000,32999771040284628000000,-5499961840047438000000,0,0,0,0,0,0,0,2161897522419686220000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1536,1600)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101101010W : Witness := #[(1,128118901023),(2,22111013311),(7,283256695222),(8,283256695222),(9,283256695222)]
def n101101101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101101010W
theorem n101101101010V : n101101101010T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n101101101010B) n101101101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-91851000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n101101101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[70411386298443096940,9150545603810721425580,-51357848531128957000000,86724702376119740000000,-52034821425671844000000,52034821425671844000000,-52034821425671844000000,17344940475223948000000,0,0,0,0,0,0,0,5843374097049431420000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101101010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1600,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101101011W : Witness := #[(4,118481677568),(7,254345548288),(8,254345548288),(9,372827225856)]
def n101101101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101101011W
theorem n101101101011V : n101101101011T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n101101101011B) n101101101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n101101101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[389220372246407680000,7226510118766848000000,-38936488259668480000000,27521637085635328000000,87691255870165760000000,-103265851174033152000000,30617000000000000000000,0,0,0,0,0,0,0,0,5935722610497239040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101101011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101101010T n101101101011T
theorem n10110110101V : n10110110101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110110101B := by
  change _ ∧ n101101101010T.valid _ _ (n10110110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101101011T.valid _ _ (n10110110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101101010B := by funext i; fin_cases i <;> rfl
  have R : n10110110101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101101010V,n101101101011V⟩

def n1011011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110110100T n10110110101T
theorem n1011011010V : n1011011010T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011010B := by
  change _ ∧ n10110110100T.valid _ _ (n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110101T.valid _ _ (n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110100B := by funext i; fin_cases i <;> rfl
  have R : n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110100V,n10110110101V⟩

def n10110110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110110W : Witness := #[(4,131910791141),(7,245392805906),(8,245392805906),(9,377303597047)]
def n10110110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110110W
theorem n10110110110V : n10110110110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110110110B) n10110110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[221119339201920410000,7313275621562001000000,-37565957692120010000000,18500861922908009000000,118429287307636003000000,-148482053461332011000000,60669766153696008000000,-7513191538424002000000,0,0,0,0,0,0,0,6006990200009759480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n10110110111V : n10110110111T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110110111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10110110111B) n10110110111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,91851000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10110110111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[337218583110468470000,7253350890058728000000,-46215020151104736000000,69322530226657104000000,-4140771830363464000000,-3754744962223816000000,-22914496641482544000000,11457248320741272000000,0,0,0,0,0,0,0,5957769126785461440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n1011011011V : n1011011011T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011011011B := by
  change _ ∧ n10110110110T.valid _ _ (n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110111T.valid _ _ (n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110110B := by funext i; fin_cases i <;> rfl
  have R : n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110110V,n10110110111V⟩

def n101101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011010T n1011011011T
theorem n101101101V : n101101101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101101101B := by
  change _ ∧ n1011011010T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011011T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011010B := by funext i; fin_cases i <;> rfl
  have R : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011010V,n1011011011V⟩

def n10110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101100T n101101101T
theorem n10110110V : n10110110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10110110B := by
  change _ ∧ n101101100T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101101T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101100B := by funext i; fin_cases i <;> rfl
  have R : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101100V,n101101101V⟩

end HTTrees.Section8.CertJ5R4
