module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011000W : Witness := #[(1,196768891698),(2,249680857330),(3,184516750324),(7,184516750324),(8,184516750324)]
def n1011000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011000W
theorem n1011000V : n1011000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011000B) n1011000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-41851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[150266447566525118440,3061014502070110007400,-14952918569807022000000,16948048034009724000000,5649349344669908000000,-5649349344669908000000,0,0,0,0,0,0,0,0,0,2048320873420006440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110010W : Witness := #[(1,196768891698),(2,249680857330),(3,184516750324),(7,184516750324),(8,184516750324)]
def n10110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110010W
theorem n10110010V : n10110010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10110010B) n10110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,30617000000,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[150266447566525118440,3061014502070110007400,-14952918569807022000000,16948048034009724000000,5649349344669908000000,-5649349344669908000000,0,0,0,0,0,0,0,0,0,2048320873420006440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101100110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100110W : Witness := #[(1,198721877727),(2,259410936762),(3,180622395171),(7,180622395171),(8,180622395171)]
def n101100110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101100110W
theorem n101100110V : n101100110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101100110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101100110B) n101100110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-91851000000,306170000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101100110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[74623755743935158060,3005322896622089580360,-14178078840959874000000,11060231745901014000000,22120463491802028000000,-22120463491802028000000,5530115872950507000000,0,0,0,0,0,0,0,0,2068651028324970060000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101100110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101100110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011001110W : Witness := #[(1,198721877727),(2,259410936762),(3,180622395171),(7,180622395171),(8,180622395171)]
def n1011001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011001110W
theorem n1011001110V : n1011001110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011001110B) n1011001110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,183702000000,-61234000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011001110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[74623755743935158060,3005322896622089580360,-14178078840959874000000,11060231745901014000000,22120463491802028000000,-22120463491802028000000,5530115872950507000000,0,0,0,0,0,0,0,0,2068651028324970060000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011001110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011001110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110011110W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10110011110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110011110W
theorem n10110011110V : n10110011110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110011110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10110011110B) n10110011110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,61234000000,122468000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10110011110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110011110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110011110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101100111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1408,1472)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100111110W : Witness := #[(1,119860233193),(2,63362935757),(7,272258943683),(8,272258943683),(9,272258943683)]
def n101100111110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101100111110W
theorem n101100111110V : n101100111110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101100111110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101100111110B) n101100111110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101100111110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[106659030573707399540,8194902053719091731460,-39738777389639986000000,33343008314969644000000,66686016629939288000000,-83357520787424110000000,25007256236227233000000,0,0,0,0,0,0,0,0,5582309739233881260000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101100111110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101100111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101100111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1472,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100111111W : Witness := #[(4,120830537988),(7,252779641341),(8,252779641341),(9,373610179329)]
def n101100111111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101100111111W
theorem n101100111111V : n101100111111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101100111111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101100111111B) n101100111111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-122468000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101100111111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[433807515580624800000,7241686105934007000000,-50135594255202978000000,92191417115688354000000,-61233999999938766000000,68632937163095958000000,-68632937163095958000000,22877645721031986000000,0,0,0,0,0,0,0,5948187887468316360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101100111111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101100111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110011111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101100111110T n101100111111T
theorem n10110011111V : n10110011111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110011111B := by
  change _ ∧ n101100111110T.valid _ _ (n10110011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101100111111T.valid _ _ (n10110011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101100111110B := by funext i; fin_cases i <;> rfl
  have R : n10110011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101100111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101100111110V,n101100111111V⟩

def n1011001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011001111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110011110T n10110011111T
theorem n1011001111V : n1011001111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011001111B := by
  change _ ∧ n10110011110T.valid _ _ (n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110011111T.valid _ _ (n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110011110B := by funext i; fin_cases i <;> rfl
  have R : n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110011110V,n10110011111V⟩

def n101100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011001110T n1011001111T
theorem n101100111V : n101100111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101100111B := by
  change _ ∧ n1011001110T.valid _ _ (n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011001111T.valid _ _ (n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011001110B := by funext i; fin_cases i <;> rfl
  have R : n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011001110V,n1011001111V⟩

def n10110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101100110T n101100111T
theorem n10110011V : n10110011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110011B := by
  change _ ∧ n101100110T.valid _ _ (n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101100111T.valid _ _ (n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101100110B := by funext i; fin_cases i <;> rfl
  have R : n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101100110V,n101100111V⟩

def n1011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110010T n10110011T
theorem n1011001V : n1011001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011001B := by
  change _ ∧ n10110010T.valid _ _ (n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110011T.valid _ _ (n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110010B := by funext i; fin_cases i <;> rfl
  have R : n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110010V,n10110011V⟩

def n101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011000T n1011001T
theorem n101100V : n101100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101100B := by
  change _ ∧ n1011000T.valid _ _ (n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011001T.valid _ _ (n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011000B := by funext i; fin_cases i <;> rfl
  have R : n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011000V,n1011001V⟩

end HTTrees.Section8.CertJ5R2
