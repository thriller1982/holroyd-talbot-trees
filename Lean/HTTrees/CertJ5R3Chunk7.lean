module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110000W : Witness := #[(4,113423542349),(7,257717638434),(8,257717638434),(9,371141180783)]
def n101101110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110000W
theorem n101101110000V : n101101110000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101110000B) n101101110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[487263258252417820000,7193829507116889000000,-50815934211702001000000,84905622807801334000000,-14835918128132444000000,-23671622807801334000000,7890540935933778000000,0,0,0,0,0,0,0,0,5908879356657217720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110001W : Witness := #[(4,103972553659),(7,264018297561),(8,264018297561),(9,367990851220)]
def n101101110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110001W
theorem n101101110001V : n101101110001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101110001B) n101101110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[602673880629042620000,7132766669197260000000,-59767465190353562000000,137168361623265070000000,-140351689298642673000000,124184792865792399000000,-77400896432911508000000,19350224108227877000000,0,0,0,0,0,0,0,5858723463737424800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110000T n101101110001T
theorem n10110111000V : n10110111000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110111000B := by
  change _ ∧ n101101110000T.valid _ _ (n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110001T.valid _ _ (n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110000B := by funext i; fin_cases i <;> rfl
  have R : n10110111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110000V,n101101110001V⟩

def n10110111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111001W : Witness := #[(4,130085477872),(7,246609681419),(8,246609681419),(9,376695159291)]
def n10110111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111001W
theorem n10110111001V : n10110111001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110111001B) n10110111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[283796254774315960000,7301482272537453000000,-45302691696033138000000,56420761852037160000000,54513962456072761000000,-107782308304119947000000,57666378460062735000000,-11533275692012547000000,0,0,0,0,0,0,0,5997303359846524440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111000T n10110111001T
theorem n1011011100V : n1011011100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011100B := by
  change _ ∧ n10110111000T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111001T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111000B := by funext i; fin_cases i <;> rfl
  have R : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111000V,n10110111001V⟩

def n101101110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110100W : Witness := #[(4,118500753781),(5,111763753343),(7,291587415261),(8,179823661917),(9,298324415698)]
def n101101110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110100W
theorem n101101110100V : n101101110100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101110100B) n101101110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[6744956859742580000,8109294318024123080000,-54517167706081685000000,128253909030820165000000,-146854682422338073000000,127841375546060907000000,-68950360656040511000000,14433192949958826000000,0,0,0,0,0,0,0,4749575290421346320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3360),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101010W : Witness := #[(0,169446289685),(4,219776006002),(5,195500849156),(7,195500849156),(9,219776006002)]
def n1011011101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101010W
theorem n1011011101010V : n1011011101010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011011101010B) n1011011101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011011101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[17229329427549850000,3142222932105412360000,-18700180972981738000000,33644409878816170000000,-14944228905834432000000,-11971298997218504000000,31414712447354224000000,-24685830471590990000000,5985649498609252000000,0,0,0,0,0,0,3499018627396881680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3360,3392),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101011W : Witness := #[(0,185297960554),(4,235811887332),(5,171539132392),(7,171539132392),(9,235811887332)]
def n1011011101011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101011W
theorem n1011011101011V : n1011011101011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011101011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011011101011B) n1011011101011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,336787000000,-612340000000,520489000000,-214319000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011011101011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[57146088397693876000,2468843413057525520000,-10504027232891728000000,-7219852554443844000000,84670391715328148000000,-133893023855985152000000,106981452576207756000000,-45286954264661044000000,7219852554443844000000,0,0,0,0,0,0,3754323328310798880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101011W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011101010T n1011011101011T
theorem n101101110101V : n101101110101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101110101B := by
  change _ ∧ n1011011101010T.valid _ _ (n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101011T.valid _ _ (n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011101010B := by funext i; fin_cases i <;> rfl
  have R : n101101110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011101010V,n1011011101011V⟩

def n10110111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110100T n101101110101T
theorem n10110111010V : n10110111010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110111010B := by
  change _ ∧ n101101110100T.valid _ _ (n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110101T.valid _ _ (n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110100B := by funext i; fin_cases i <;> rfl
  have R : n10110111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110100V,n101101110101V⟩

def n10110111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111011W : Witness := #[(0,354550657152),(4,322724671424),(9,322724671424)]
def n10110111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111011W
theorem n10110111011V : n10110111011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110111011B) n10110111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,153085000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1197158741642096128000,-4599905163811392000000,0,0,49404306324943040000000,-69166028854920256000000,39523445059954432000000,-9880861264988608000000,0,0,0,0,0,0,0,5138047857794076160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111010T n10110111011T
theorem n1011011101V : n1011011101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011101B := by
  change _ ∧ n10110111010T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111011T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111010B := by funext i; fin_cases i <;> rfl
  have R : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111010V,n10110111011V⟩

def n101101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011100T n1011011101T
theorem n101101110V : n101101110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101110B := by
  change _ ∧ n1011011100T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011100B := by funext i; fin_cases i <;> rfl
  have R : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011100V,n1011011101V⟩

def n10110111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111100W : Witness := #[(4,128829424986),(7,247447050010),(8,247447050010),(9,376276474995)]
def n10110111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111100W
theorem n10110111100V : n10110111100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110111100B) n10110111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[299134527840588480000,7293366914828085000000,-45456517980937020000000,60608690641249360000000,38505741009531490000000,-83962258990468510000000,41824802155546595000000,-7576086330156170000000,0,0,0,0,0,0,0,5990637554159395800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111101W : Witness := #[(4,129996306557),(7,246669128962),(8,246669128962),(9,376665435519)]
def n10110111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111101W
theorem n10110111101V : n10110111101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110111101B) n10110111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[284885169096615260000,7300906136664777000000,-52865881050006878000000,109711859017869425000000,-83074955935725094000000,60826074885718216000000,-42149365639285223000000,11532365639285223000000,0,0,0,0,0,0,0,5996830132428315960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111100T n10110111101T
theorem n1011011110V : n1011011110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011110B := by
  change _ ∧ n10110111100T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111101T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111100B := by funext i; fin_cases i <;> rfl
  have R : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111100V,n10110111101V⟩

def n1011011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111W : Witness := #[(0,358085635579),(4,320957182211),(9,320957182211)]
def n1011011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111W
theorem n1011011111V : n1011011111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011011111B) n1011011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1251303171949312946000,-4742394841726430000000,0,9826746047754187000000,9826746047754187000000,-9826746047754187000000,0,0,0,0,0,0,0,0,0,5109907944832177240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011110T n1011011111T
theorem n101101111V : n101101111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101111B := by
  change _ ∧ n1011011110T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011110B := by funext i; fin_cases i <;> rfl
  have R : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011110V,n1011011111V⟩

def n10110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101110T n101101111T
theorem n10110111V : n10110111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110111B := by
  change _ ∧ n101101110T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101110B := by funext i; fin_cases i <;> rfl
  have R : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110V,n101101111V⟩

end HTTrees.Section8.CertJ5R3
