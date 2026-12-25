module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111000W : Witness := #[(1,124045458574),(2,45371816774),(7,276860908217),(8,276860908217),(9,276860908217)]
def n101101111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111000W
theorem n101101111000V : n101101111000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111000B) n101101111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[82833882986502149720,8625777321063298145720,-40994103220229887000000,25429951280639667000000,110196455549438557000000,-161056358110717891000000,84766504268798890000000,-16953300853759778000000,0,0,0,0,0,0,0,5699144155731996000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111001W : Witness := #[(4,114545360665),(7,256969759556),(8,256969759556),(9,371515120222)]
def n101101111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111001W
theorem n101101111001V : n101101111001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111001B) n101101111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[371860164929104855000,7201077575263026000000,-47205858769956312000000,74315823462445390000000,-7867643128326052000000,-16588858769956312000000,-2653462794206714000000,3507035307510922000000,0,0,0,0,0,0,0,5914832786635226480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111001W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111000T n101101111001T
theorem n10110111100V : n10110111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111100B := by
  change _ ∧ n101101111000T.valid _ _ (n10110111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111001T.valid _ _ (n10110111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111000B := by funext i; fin_cases i <;> rfl
  have R : n10110111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111000V,n101101111001V⟩

def n101101111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111010W : Witness := #[(4,114545360665),(7,256969759556),(8,256969759556),(9,371515120222)]
def n101101111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111010W
theorem n101101111010V : n101101111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111010B) n101101111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[371860164929104855000,7201077575263026000000,-47205858769956312000000,74315823462445390000000,-7867643128326052000000,-16588858769956312000000,-2653462794206714000000,3507035307510922000000,0,0,0,0,0,0,0,5914832786635226480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111010W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111011W : Witness := #[(4,105015848592),(7,263322767605),(8,263322767605),(9,368338616197)]
def n101101111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111011W
theorem n101101111011V : n101101111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111011B) n101101111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-122468000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[496690861607670904000,7139507397746451000000,-56435072230335995000000,127362838109116803000000,-133793378581799331000000,130530153175639817000000,-87004117060487128000000,22554846824207098000000,0,0,0,0,0,0,0,5864260174293845480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111010T n101101111011T
theorem n10110111101V : n10110111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111101B := by
  change _ ∧ n101101111010T.valid _ _ (n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111011T.valid _ _ (n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111010B := by funext i; fin_cases i <;> rfl
  have R : n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111010V,n101101111011V⟩

def n1011011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111100T n10110111101T
theorem n1011011110V : n1011011110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011110B := by
  change _ ∧ n10110111100T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111101T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111100B := by funext i; fin_cases i <;> rfl
  have R : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111100V,n10110111101V⟩

end HTTrees.Section8.CertJ5R6
