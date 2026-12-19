module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011000W : Witness := #[(1,203491360657),(2,258584887984),(3,179307917120),(7,179307917120),(8,179307917120)]
def n1011011000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011000W
theorem n1011011000V : n1011011000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011011000B) n1011011000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011011000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[55205568781384853460,3161154517053029419520,-14042388478446032000000,5489870498463040000000,38429093489241280000000,-38429093489241280000000,10979740996926080000000,0,0,0,0,0,0,0,0,2118300296340025460000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n101101100100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1664,1728)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100100W : Witness := #[(1,119860233193),(2,63362935757),(7,272258943683),(8,272258943683),(9,272258943683)]
def n101101100100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101100100W
theorem n101101100100V : n101101100100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101100100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101100100B) n101101100100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101100100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[106659030573707399540,8194902053719091731460,-39738777389639986000000,33343008314969644000000,66686016629939288000000,-83357520787424110000000,25007256236227233000000,0,0,0,0,0,0,0,0,5582309739233881260000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101100100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101100100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101100101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1728,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100101W : Witness := #[(1,114453300001),(4,18733687314),(7,282693108457),(8,282693108457),(9,301426795771)]
def n101101100101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101100101W
theorem n101101100101V : n101101100101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101100101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101100101B) n101101100101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-91851000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101100101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[70827791233652533780,9346772268559910000000,-52504858714260552000000,88846426234250642000000,-53651997323246028000000,53651997323246028000000,-53651997323246028000000,17883999107748676000000,0,0,0,0,0,0,0,5990401460467177420000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101100101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101100101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101100100T n101101100101T
theorem n10110110010V : n10110110010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110110010B := by
  change _ ∧ n101101100100T.valid _ _ (n10110110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101100101T.valid _ _ (n10110110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101100100B := by funext i; fin_cases i <;> rfl
  have R : n10110110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101100100V,n101101100101V⟩

def n10110110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110011W : Witness := #[(4,132939194945),(7,244707203370),(8,244707203370),(9,377646398315)]
def n10110110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110011W
theorem n10110110011V : n10110110011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110110011B) n10110110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-61234000000,336787000000,-398021000000,183702000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[248948126785065100000,7319920138539645000000,-37461002227896450000000,14336202673475740000000,134678597994893195000000,-172787798440472485000000,76866599108841420000000,-11562399777210355000000,0,0,0,0,0,0,0,6012447884149384600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011011001V : n1011011001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011001B := by
  change _ ∧ n10110110010T.valid _ _ (n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110011T.valid _ _ (n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110010B := by funext i; fin_cases i <;> rfl
  have R : n1011011001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110010V,n10110110011V⟩

def n101101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011000T n1011011001T
theorem n101101100V : n101101100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101100B := by
  change _ ∧ n1011011000T.valid _ _ (n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011001T.valid _ _ (n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011000B := by funext i; fin_cases i <;> rfl
  have R : n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011000V,n1011011001V⟩

def n10110110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110100W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10110110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110100W
theorem n10110110100V : n10110110100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110110100B) n10110110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110100W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n10110110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110101W : Witness := #[(4,120481701876),(7,253012198749),(8,253012198749),(9,373493900625)]
def n10110110101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110101W
theorem n10110110101V : n10110110101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110110101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110110101B) n10110110101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-91851000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110110101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[401072637295378680000,7239432275814375000000,-50167635200926290000000,84473423467233165000000,-26559313777208742000000,11066364799012476000000,-26559313777208742000000,11435262755435625000000,0,0,0,0,0,0,0,5946336632826525000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110110100T n10110110101T
theorem n1011011010V : n1011011010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011010B := by
  change _ ∧ n10110110100T.valid _ _ (n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110101T.valid _ _ (n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110100B := by funext i; fin_cases i <;> rfl
  have R : n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110100V,n10110110101V⟩

def n10110110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110110W : Witness := #[(4,131910791141),(7,245392805906),(8,245392805906),(9,377303597047)]
def n10110110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110110W
theorem n10110110110V : n10110110110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110110110B) n10110110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[261506466125560380000,7313275621562001000000,-37565957692120010000000,18500861922908009000000,118429287307636003000000,-148482053461332011000000,60669766153696008000000,-7513191538424002000000,0,0,0,0,0,0,0,6006990200009759480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
def n10110110111W : Witness := #[(4,133729451239),(7,244180365841),(8,244180365841),(9,377909817080)]
def n10110110111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110111W
theorem n10110110111V : n10110110111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110110111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110110111B) n10110110111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,91851000000,-30617000000,-61234000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110110111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[239297922589507020000,7325025984461640000000,-44856421565723382000000,67284632348585073000000,-2668956696154405000000,-4094394608584463000000,-23140929739076720000000,11570464869538360000000,0,0,0,0,0,0,0,6016641732159947200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011011011V : n1011011011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011011B := by
  change _ ∧ n10110110110T.valid _ _ (n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110111T.valid _ _ (n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110110B := by funext i; fin_cases i <;> rfl
  have R : n1011011011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110110V,n10110110111V⟩

def n101101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011010T n1011011011T
theorem n101101101V : n101101101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101101B := by
  change _ ∧ n1011011010T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011011T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011010B := by funext i; fin_cases i <;> rfl
  have R : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011010V,n1011011011V⟩

def n10110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101100T n101101101T
theorem n10110110V : n10110110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110110B := by
  change _ ∧ n101101100T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101101T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101100B := by funext i; fin_cases i <;> rfl
  have R : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101100V,n101101101V⟩

end HTTrees.Section8.CertJ5R3
