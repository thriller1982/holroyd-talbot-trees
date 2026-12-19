module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100000W : Witness := #[(1,220107421442),(2,230919135512),(3,182991147682),(7,182991147682),(8,182991147682)]
def n10111100000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100000W
theorem n10111100000V : n10111100000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111100000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111100000B) n10111100000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111100000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[20788833217672650760,3998252884963473355360,-20943148670928066000000,28013199842898970000000,0,0,-11205279937159588000000,5602639968579794000000,0,0,0,0,0,0,0,2291269833578502760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100001W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10111100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100001W
theorem n10111100001V : n10111100001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111100001B) n10111100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100001W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111100000T n10111100001T
theorem n1011110000V : n1011110000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011110000B := by
  change _ ∧ n10111100000T.valid _ _ (n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111100001T.valid _ _ (n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111100000B := by funext i; fin_cases i <;> rfl
  have R : n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100000V,n10111100001V⟩

def n10111100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100010W : Witness := #[(4,120307109005),(7,253128593996),(8,253128593996),(9,373435703002)]
def n10111100010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100010W
theorem n10111100010V : n10111100010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111100010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111100010B) n10111100010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111100010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[329535820687313200000,7238304231287766000000,-46500228974253192000000,69750343461379788000000,-766305299004256000000,-14733771025746808000000,-11816633568314362000000,7750038162375532000000,0,0,0,0,0,0,0,5945410077782361680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100010W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100011W : Witness := #[(4,136956312200),(7,242029125200),(8,242029125200),(9,378985437400)]
def n10111100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100011W
theorem n10111100011V : n10111100011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111100011B) n10111100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-153085000000,428638000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[116029324774648000000,7345874733124200000000,-32857837220614600000000,1264660125608200000000,147627148463764400000000,-177267971368758000000000,77030588547503200000000,-11603397136875800000000,0,0,0,0,0,0,0,6033766511175416000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011110001V : n1011110001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011110001B := by
  change _ ∧ n10111100010T.valid _ _ (n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111100011T.valid _ _ (n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111100010B := by funext i; fin_cases i <;> rfl
  have R : n1011110001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100010V,n10111100011V⟩

def n101111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110000T n1011110001T
theorem n101111000V : n101111000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101111000B := by
  change _ ∧ n1011110000T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110001T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110000B := by funext i; fin_cases i <;> rfl
  have R : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110000V,n1011110001V⟩

def n10111100100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100100W : Witness := #[(4,128465847014),(7,247689435324),(8,247689435324),(9,376155282338)]
def n10111100100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100100W
theorem n10111100100V : n10111100100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111100100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111100100B) n10111100100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111100100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[224909578639279760000,7291017837557454000000,-37917537206574540000000,22750522323944724000000,106735044647889448000000,-137069074413149080000000,57017790927231994000000,-7583507441314908000000,0,0,0,0,0,0,0,5988708065258123920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n10111100101W : Witness := #[(4,129930809407),(7,246712793728),(8,246712793728),(9,376643603136)]
def n10111100101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100101W
theorem n10111100101V : n10111100101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111100101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111100101B) n10111100101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111100101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[206123154840134880000,7300482959585088000000,-45321633633421056000000,71960542041776320000000,-15107211211140352000000,7956183183289472000000,-27041485986074560000000,11531697197214912000000,0,0,0,0,0,0,0,5996482542551754240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100101W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011110010V : n1011110010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011110010B := by
  change _ ∧ n10111100100T.valid _ _ (n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111100101T.valid _ _ (n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111100100B := by funext i; fin_cases i <;> rfl
  have R : n1011110010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100100V,n10111100101V⟩

def n1011110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011W : Witness := #[(4,142054935906),(7,238630042729),(8,238630042729),(9,380684978635)]
def n1011110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110011W
theorem n1011110011V : n1011110011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011110011B) n1011110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-122468000000,306170000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[50645458128474040000,7378816940882205000000,-39487520136768756000000,41051904255334336000000,58105231762807606000000,-78631183890474774000000,23310863981735590000000,0,0,0,0,0,0,0,0,6060824635251253400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n101111001V : n101111001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101111001B := by
  change _ ∧ n1011110010T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110011T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110010B := by funext i; fin_cases i <;> rfl
  have R : n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110010V,n1011110011V⟩

def n10111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111000T n101111001T
theorem n10111100V : n10111100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111100B := by
  change _ ∧ n101111000T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111001T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111000B := by funext i; fin_cases i <;> rfl
  have R : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111000V,n101111001V⟩

end HTTrees.Section8.CertJ5R5
