module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101000W : Witness := #[(1,96584832645),(2,319103944517),(3,88739081240),(5,159046989559),(7,247786070799),(8,88739081240)]
def n101101000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101000W
theorem n101101000V : n101101000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101000B) n101101000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[49082710418524048100,2407942717625102939260,-13553700141004217000000,23888012831603463000000,-18454163930953303000000,17889856709631046000000,-7586466129652983000000,0,0,0,0,0,0,0,0,1005426859171268100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011010010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010010W : Witness := #[(1,198721877727),(2,259410936762),(3,180622395171),(7,180622395171),(8,180622395171)]
def n1011010010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010010W
theorem n1011010010V : n1011010010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011010010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011010010B) n1011010010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-91851000000,336787000000,-336787000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011010010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[74623755743935158060,3005322896622089580360,-14178078840959874000000,11060231745901014000000,22120463491802028000000,-22120463491802028000000,5530115872950507000000,0,0,0,0,0,0,0,0,2068651028324970060000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010010W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011010010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110100110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110100110W : Witness := #[(1,103917671646),(2,320687431870),(3,92235711449),(5,149343881069),(7,241579592518),(8,92235711449)]
def n10110100110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110100110W
theorem n10110100110V : n10110100110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110100110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10110100110B) n10110100110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10110100110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[9154129290115801880,2416099611441929213600,-13446339998985521000000,24340327048727804000000,-26088807877983344000000,39806192698052063000000,-29585769536494424000000,7396442384123606000000,0,0,0,0,0,0,0,1081760099947097880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110100110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110100110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1664,1728)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001110W : Witness := #[(1,124045458574),(2,45371816774),(7,276860908217),(8,276860908217),(9,276860908217)]
def n101101001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101001110W
theorem n101101001110V : n101101001110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101001110B) n101101001110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,61234000000,153085000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101001110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[82833882986502149720,8625777321063298145720,-40994103220229887000000,25429951280639667000000,110196455549438557000000,-161056358110717891000000,84766504268798890000000,-16953300853759778000000,0,0,0,0,0,0,0,5699144155731996000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101001110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101001110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1728,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001111W : Witness := #[(4,116518215888),(7,255654522741),(8,255654522741),(9,372172738629)]
def n101101001111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101001111W
theorem n101101001111V : n101101001111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101001111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101001111B) n101101001111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101001111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[485147075749789800000,7213824192845907000000,-50531685352410078000000,81148685352379461000000,-4259936306918301000000,-34184438215812279000000,11394812738604093000000,0,0,0,0,0,0,0,0,5925302624074128360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101001111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101001111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110100111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101001110T n101101001111T
theorem n10110100111V : n10110100111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110100111B := by
  change _ ∧ n101101001110T.valid _ _ (n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101001111T.valid _ _ (n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101001110B := by funext i; fin_cases i <;> rfl
  have R : n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101001110V,n101101001111V⟩

def n1011010011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110100110T n10110100111T
theorem n1011010011V : n1011010011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011010011B := by
  change _ ∧ n10110100110T.valid _ _ (n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110100111T.valid _ _ (n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110100110B := by funext i; fin_cases i <;> rfl
  have R : n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110100110V,n10110100111V⟩

def n101101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011010010T n1011010011T
theorem n101101001V : n101101001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101001B := by
  change _ ∧ n1011010010T.valid _ _ (n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010011T.valid _ _ (n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011010010B := by funext i; fin_cases i <;> rfl
  have R : n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010010V,n1011010011V⟩

def n10110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101000T n101101001T
theorem n10110100V : n10110100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110100B := by
  change _ ∧ n101101000T.valid _ _ (n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101001T.valid _ _ (n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101000B := by funext i; fin_cases i <;> rfl
  have R : n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101000V,n101101001V⟩

end HTTrees.Section8.CertJ5R2
