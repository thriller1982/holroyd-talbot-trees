module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011100100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100100W : Witness := #[(1,200091267778),(2,270968832790),(3,176313299811),(7,176313299811),(8,176313299811)]
def n1011100100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011100100W
theorem n1011100100V : n1011100100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011100100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011100100B) n1011100100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011100100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[320592138478260840,2910069003125031846200,-13296484447722118000000,5398184300313387000000,37787290102193709000000,-37787290102193709000000,10796368600626774000000,0,0,0,0,0,0,0,0,2082906077490068840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011100100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011100100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001010W : Witness := #[(4,121417892325),(7,252388071783),(8,252388071783),(9,373805964108)]
def n10111001010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001010W
theorem n10111001010V : n10111001010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111001010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10111001010B) n10111001010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10111001010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[426814876203099750000,7245481002305364000000,-50081645171995191000000,80698645171964574000000,-11737279578245697000000,-11152354827943575000000,-11737279578245697000000,7727365593780111000000,0,0,0,0,0,0,0,5951304945609210720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001011W : Witness := #[(4,132939194945),(7,244707203370),(8,244707203370),(9,377646398315)]
def n10111001011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001011W
theorem n10111001011V : n10111001011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111001011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10111001011B) n10111001011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-61234000000,336787000000,-398021000000,183702000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10111001011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[289650120101375750000,7319920138539645000000,-37461002227896450000000,14336202673475740000000,134678597994893195000000,-172787798440472485000000,76866599108841420000000,-11562399777210355000000,0,0,0,0,0,0,0,6012447884149384600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111001010T n10111001011T
theorem n1011100101V : n1011100101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011100101B := by
  change _ ∧ n10111001010T.valid _ _ (n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001011T.valid _ _ (n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001010B := by funext i; fin_cases i <;> rfl
  have R : n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001010V,n10111001011V⟩

def n101110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100100T n1011100101T
theorem n101110010V : n101110010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101110010B := by
  change _ ∧ n1011100100T.valid _ _ (n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100101T.valid _ _ (n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100100B := by funext i; fin_cases i <;> rfl
  have R : n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100100V,n1011100101V⟩

def n10111001100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001100W : Witness := #[(4,129626242061),(7,246915838626),(8,246915838626),(9,376542080687)]
def n10111001100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001100W
theorem n10111001100V : n10111001100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111001100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10111001100B) n10111001100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10111001100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[329091873287142350000,7298515149956121000000,-41767877809242847000000,34585766653181637000000,94686633427728541000000,-132863455658940783000000,56887522271667331000000,-7559822231212242000000,0,0,0,0,0,0,0,5994866219884817080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001101W : Witness := #[(4,46796936465),(6,302135375690),(8,302135375690),(9,348932312155)]
def n10111001101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001101W
theorem n10111001101V : n10111001101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111001101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n10111001101B) n10111001101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-91851000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n10111001101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1315200985687627750000,-1099551971375255500000,-19933739398750365000000,33482563607497810000000,14202612183754745000000,-4952133386254015000000,-22799303006248175000000,10683260601249635000000,0,0,0,0,0,0,0,5555295512649810200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111001100T n10111001101T
theorem n1011100110V : n1011100110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011100110B := by
  change _ ∧ n10111001100T.valid _ _ (n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001101T.valid _ _ (n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001100V,n10111001101V⟩

def n1011100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100111W : Witness := #[(4,137437944115),(7,241708037257),(8,241708037257),(9,379145981372)]
def n1011100111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011100111W
theorem n1011100111V : n1011100111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011100111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011100111B) n1011100111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011100111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[236091086630494250000,7348986556933476000000,-44402249860185414000000,54995062278611597000000,44256312698177823000000,-73857812604968099000000,23216625023333048000000,0,0,0,0,0,0,0,0,6036322506066592480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011100111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011100111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100110T n1011100111T
theorem n101110011V : n101110011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101110011B := by
  change _ ∧ n1011100110T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100111T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100110B := by funext i; fin_cases i <;> rfl
  have R : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110V,n1011100111V⟩

def n10111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110010T n101110011T
theorem n10111001V : n10111001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10111001B := by
  change _ ∧ n101110010T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110011T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110010B := by funext i; fin_cases i <;> rfl
  have R : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010V,n101110011V⟩

end HTTrees.Section8.CertJ5R2
