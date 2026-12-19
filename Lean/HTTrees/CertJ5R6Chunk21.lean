module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110000W : Witness := #[(4,114352344522),(7,257098436986),(8,257098436986),(9,371450781507)]
def n10111110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111110000W
theorem n10111110000V : n10111110000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111110000B) n10111110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[374388556664312814000,7199830497950181000000,-47229497071202172000000,66473788493802353000000,27115874267800543000000,-74345371339002715000000,39357914226001810000000,-7871582845200362000000,0,0,0,0,0,0,0,5913808460247905880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111110000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110001W : Witness := #[(4,115930367002),(7,256046421998),(8,256046421998),(9,371976789001)]
def n10111110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111110001W
theorem n10111110001V : n10111110001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111110001B) n10111110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[353717441080002574000,7210026101206383000000,-54875613116189362000000,116850106325440426000000,-96881426465032979000000,72622813348843617000000,-45555253395374468000000,11388813348843617000000,0,0,0,0,0,0,0,5922182941398680840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111110001W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111110000T n10111110001T
theorem n1011111000V : n1011111000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011111000B := by
  change _ ∧ n10111110000T.valid _ _ (n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111110001T.valid _ _ (n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111110000B := by funext i; fin_cases i <;> rfl
  have R : n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111110000V,n10111110001V⟩

def n1011111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111001W : Witness := #[(0,355221911776),(4,322389044112),(9,322389044112)]
def n1011111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011111001W
theorem n1011111001V : n1011111001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011111001B) n1011111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-91851000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[921193214758076848000,-4626962430822896000000,9870585363577104000000,-29611756090731312000000,69094097545039728000000,-49352926817885520000000,9870585363577104000000,0,0,0,0,0,0,0,0,5132704389060094080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011111001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011111000T n1011111001T
theorem n101111100V : n101111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111100B := by
  change _ ∧ n1011111000T.valid _ _ (n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011111001T.valid _ _ (n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011111000B := by funext i; fin_cases i <;> rfl
  have R : n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111000V,n1011111001V⟩

def n1011111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111010W : Witness := #[(4,53545105310),(6,297636596460),(8,297636596460),(9,351181701770)]
def n1011111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011111010W
theorem n1011111010V : n1011111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011111010B) n1011111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1170925669585993970000,-1485638177764486200000,-18225479347631640000000,39729739673815820000000,-3278780978552540000000,-5833958695263280000000,-1639390489276270000000,0,0,0,0,0,0,0,0,5591107684807886800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111011W : Witness := #[(0,364539662739),(4,317730168631),(9,317730168631)]
def n1011111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011111011W
theorem n1011111011V : n1011111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011111011B) n1011111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1068047590192338703000,-5002546995505290000000,9727944572975327000000,-19455889145950654000000,38911778291901308000000,-19455889145950654000000,0,0,0,0,0,0,0,0,0,5058531177947170040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011111011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011111010T n1011111011T
theorem n101111101V : n101111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111101B := by
  change _ ∧ n1011111010T.valid _ _ (n101111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011111011T.valid _ _ (n101111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011111010B := by funext i; fin_cases i <;> rfl
  have R : n101111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111010V,n1011111011V⟩

def n10111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111100T n101111101T
theorem n10111110V : n10111110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111110B := by
  change _ ∧ n101111100T.valid _ _ (n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111101T.valid _ _ (n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111100B := by funext i; fin_cases i <;> rfl
  have R : n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111100V,n101111101V⟩

def n10111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111111W : Witness := #[(0,364539662739),(4,317730168631),(9,317730168631)]
def n10111111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111111W
theorem n10111111V : n10111111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10111111B) n10111111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10111111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1068047590192338703000,-5002546995505290000000,9727944572975327000000,-19455889145950654000000,38911778291901308000000,-19455889145950654000000,0,0,0,0,0,0,0,0,0,5058531177947170040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111110T n10111111T
theorem n1011111V : n1011111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011111B := by
  change _ ∧ n10111110T.valid _ _ (n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111111T.valid _ _ (n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111110B := by funext i; fin_cases i <;> rfl
  have R : n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111110V,n10111111V⟩

end HTTrees.Section8.CertJ5R6
