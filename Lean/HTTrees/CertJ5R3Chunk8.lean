module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000W : Witness := #[(1,214900481742),(2,226787494287),(3,186104007990),(7,186104007990),(8,186104007990)]
def n10111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111000W
theorem n10111000V : n10111000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111000B) n10111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[13425029216263904760,3887870404934082274860,-21546179350564071000000,34187678475778980000000,-11395892825259660000000,0,0,0,0,0,0,0,0,0,0,2237066736828236760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100100W : Witness := #[(1,203491360657),(2,258584887984),(3,179307917120),(7,179307917120),(8,179307917120)]
def n1011100100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011100100W
theorem n1011100100V : n1011100100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011100100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011100100B) n1011100100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011100100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[55205568781384853460,3161154517053029419520,-14042388478446032000000,5489870498463040000000,38429093489241280000000,-38429093489241280000000,10979740996926080000000,0,0,0,0,0,0,0,0,2118300296340025460000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n101110010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1408,1472)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010100W : Witness := #[(1,119860233193),(2,63362935757),(7,272258943683),(8,272258943683),(9,272258943683)]
def n101110010100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110010100W
theorem n101110010100V : n101110010100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110010100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101110010100B) n101110010100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101110010100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[106659030573707399540,8194902053719091731460,-39738777389639986000000,33343008314969644000000,66686016629939288000000,-83357520787424110000000,25007256236227233000000,0,0,0,0,0,0,0,0,5582309739233881260000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110010100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110010100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1472,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010101W : Witness := #[(1,114453300001),(4,18733687314),(7,282693108457),(8,282693108457),(9,301426795771)]
def n101110010101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110010101W
theorem n101110010101V : n101110010101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110010101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101110010101B) n101110010101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-91851000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101110010101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[70827791233652533780,9346772268559910000000,-52504858714260552000000,88846426234250642000000,-53651997323246028000000,53651997323246028000000,-53651997323246028000000,17883999107748676000000,0,0,0,0,0,0,0,5990401460467177420000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110010101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110010101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110010100T n101110010101T
theorem n10111001010V : n10111001010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111001010B := by
  change _ ∧ n101110010100T.valid _ _ (n10111001010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110010101T.valid _ _ (n10111001010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110010100B := by funext i; fin_cases i <;> rfl
  have R : n10111001010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010100V,n101110010101V⟩

def n10111001011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001011W : Witness := #[(4,132939194945),(7,244707203370),(8,244707203370),(9,377646398315)]
def n10111001011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001011W
theorem n10111001011V : n10111001011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111001011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111001011B) n10111001011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-61234000000,336787000000,-398021000000,183702000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111001011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[248948126785065100000,7319920138539645000000,-37461002227896450000000,14336202673475740000000,134678597994893195000000,-172787798440472485000000,76866599108841420000000,-11562399777210355000000,0,0,0,0,0,0,0,6012447884149384600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n1011100101V : n1011100101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011100101B := by
  change _ ∧ n10111001010T.valid _ _ (n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001011T.valid _ _ (n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001010B := by funext i; fin_cases i <;> rfl
  have R : n1011100101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001010V,n10111001011V⟩

def n101110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100100T n1011100101T
theorem n101110010V : n101110010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110010B := by
  change _ ∧ n1011100100T.valid _ _ (n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100101T.valid _ _ (n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100100B := by funext i; fin_cases i <;> rfl
  have R : n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100100V,n1011100101V⟩

def n10111001100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001100W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10111001100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001100W
theorem n10111001100V : n10111001100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111001100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111001100B) n10111001100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111001100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001100W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n10111001101W : Witness := #[(4,120481701876),(7,253012198749),(8,253012198749),(9,373493900625)]
def n10111001101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001101W
theorem n10111001101V : n10111001101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111001101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111001101B) n10111001101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-91851000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111001101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[401072637295378680000,7239432275814375000000,-50167635200926290000000,84473423467233165000000,-26559313777208742000000,11066364799012476000000,-26559313777208742000000,11435262755435625000000,0,0,0,0,0,0,0,5946336632826525000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011100110V : n1011100110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011100110B := by
  change _ ∧ n10111001100T.valid _ _ (n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001101T.valid _ _ (n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001100V,n10111001101V⟩

def n10111001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001110W : Witness := #[(4,131910791141),(7,245392805906),(8,245392805906),(9,377303597047)]
def n10111001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001110W
theorem n10111001110V : n10111001110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111001110B) n10111001110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111001110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[261506466125560380000,7313275621562001000000,-37565957692120010000000,18500861922908009000000,118429287307636003000000,-148482053461332011000000,60669766153696008000000,-7513191538424002000000,0,0,0,0,0,0,0,6006990200009759480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001111W : Witness := #[(4,133729451239),(7,244180365841),(8,244180365841),(9,377909817080)]
def n10111001111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111001111W
theorem n10111001111V : n10111001111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111001111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111001111B) n10111001111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,91851000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111001111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[239297922589507020000,7325025984461640000000,-44856421565723382000000,67284632348585073000000,-2668956696154405000000,-4094394608584463000000,-23140929739076720000000,11570464869538360000000,0,0,0,0,0,0,0,6016641732159947200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111001111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111001111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111001110T n10111001111T
theorem n1011100111V : n1011100111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011100111B := by
  change _ ∧ n10111001110T.valid _ _ (n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001111T.valid _ _ (n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111001110B := by funext i; fin_cases i <;> rfl
  have R : n1011100111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001110V,n10111001111V⟩

def n101110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100110T n1011100111T
theorem n101110011V : n101110011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101110011B := by
  change _ ∧ n1011100110T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100111T.valid _ _ (n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100110B := by funext i; fin_cases i <;> rfl
  have R : n101110011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110V,n1011100111V⟩

def n10111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110010T n101110011T
theorem n10111001V : n10111001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111001B := by
  change _ ∧ n101110010T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110011T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110010B := by funext i; fin_cases i <;> rfl
  have R : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010V,n101110011V⟩

def n1011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111000T n10111001T
theorem n1011100V : n1011100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011100B := by
  change _ ∧ n10111000T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111000B := by funext i; fin_cases i <;> rfl
  have R : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111000V,n10111001V⟩

end HTTrees.Section8.CertJ5R3
