module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110000W : Witness := #[(1,224412886548),(2,225583793886),(3,183334439855),(7,183334439855),(8,183334439855)]
def n1011110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110000W
theorem n1011110000V : n1011110000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011110000B) n1011110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[30758803590821431440,4193398406351861749080,-21159053707795013000000,22452602180162140000000,22452602180162140000000,-33678903270243210000000,11226301090081070000000,0,0,0,0,0,0,0,0,2336088778129639440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n101111000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1664,1728)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000100W : Witness := #[(1,119860233193),(2,63362935757),(7,272258943683),(8,272258943683),(9,272258943683)]
def n101111000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111000100W
theorem n101111000100V : n101111000100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101111000100B) n101111000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101111000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[106659030573707399540,8194902053719091731460,-39738777389639986000000,33343008314969644000000,66686016629939288000000,-83357520787424110000000,25007256236227233000000,0,0,0,0,0,0,0,0,5582309739233881260000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111000100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111000100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1728,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000101W : Witness := #[(4,117439272495),(7,255040485003),(8,255040485003),(9,372479757498)]
def n101111000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111000101W
theorem n101111000101V : n101111000101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101111000101B) n101111000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101111000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[333951715142332065000,7219775139583734000000,-46851447176021106000000,81681383499347925000000,-46851447176021106000000,54042723587979936000000,-57638361793959351000000,19212787264653117000000,0,0,0,0,0,0,0,5930190622364458320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111000101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101111000100T n101111000101T
theorem n10111100010V : n10111100010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111100010B := by
  change _ ∧ n101111000100T.valid _ _ (n10111100010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111000101T.valid _ _ (n10111100010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111100010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101111000100B := by funext i; fin_cases i <;> rfl
  have R : n10111100010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111000100V,n101111000101V⟩

def n10111100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100011W : Witness := #[(4,131719006963),(7,245520662025),(8,245520662025),(9,377239668988)]
def n10111100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100011W
theorem n10111100011V : n10111100011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111100011B) n10111100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-153085000000,428638000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[146896051810558381000,7312036503994404000000,-33552689709910954000000,2387114146727420000000,146665045017239494000000,-176733469454117194000000,76816787781653001000000,-11549946945405596000000,0,0,0,0,0,0,0,6005972411610909920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111100010T n10111100011T
theorem n1011110001V : n1011110001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110001B := by
  change _ ∧ n10111100010T.valid _ _ (n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111100011T.valid _ _ (n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111100010B := by funext i; fin_cases i <;> rfl
  have R : n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100010V,n10111100011V⟩

def n101111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110000T n1011110001T
theorem n101111000V : n101111000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111000B := by
  change _ ∧ n1011110000T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110001T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110000B := by funext i; fin_cases i <;> rfl
  have R : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110000V,n1011110001V⟩

def n10111100100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100100W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10111100100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100100W
theorem n10111100100V : n10111100100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111100100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111100100B) n10111100100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111100100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100100W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100101W : Witness := #[(4,119387904713),(7,253741396858),(8,253741396858),(9,373129301571)]
def n10111100101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100101W
theorem n10111100101V : n10111100101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111100101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111100101B) n10111100101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111100101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[308425841889923631000,7232365252350693000000,-46612802085608316000000,73574502607010395000000,-15537600695202772000000,7310598957195842000000,-26503499130996535000000,11424099826199307000000,0,0,0,0,0,0,0,5940531909623639640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111100100T n10111100101T
theorem n1011110010V : n1011110010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110010B := by
  change _ ∧ n10111100100T.valid _ _ (n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111100101T.valid _ _ (n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111100100B := by funext i; fin_cases i <;> rfl
  have R : n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100100V,n10111100101V⟩

def n1011110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011W : Witness := #[(4,135342638986),(7,243104907343),(8,243104907343),(9,378447546329)]
def n1011110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110011W
theorem n1011110011V : n1011110011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011110011B) n1011110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-122468000000,306170000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[99428720168989982000,7335448790495007000000,-40515072110889424000000,42970001273627600000000,56324141674584882000000,-77809142311398682000000,23173857051909986000000,0,0,0,0,0,0,0,0,6025202833496596360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110010T n1011110011T
theorem n101111001V : n101111001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111001B := by
  change _ ∧ n1011110010T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110011T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110010B := by funext i; fin_cases i <;> rfl
  have R : n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110010V,n1011110011V⟩

def n10111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111000T n101111001T
theorem n10111100V : n10111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111100B := by
  change _ ∧ n101111000T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111001T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111000B := by funext i; fin_cases i <;> rfl
  have R : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111000V,n101111001V⟩

end HTTrees.Section8.CertJ5R6
