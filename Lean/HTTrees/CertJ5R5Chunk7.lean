module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111000W : Witness := #[(2,412481422475),(3,745243548),(5,292641423441),(7,293386666989),(8,745243548)]
def n10110111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111000W
theorem n10110111000V : n10110111000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110111000B) n10110111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[10724047203284520000,1420924415990860090500,-5427563941323815000000,228171217091160000000,8754448366111053000000,18079324774950006000000,-26970675871315755000000,8982619583202213000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110010W : Witness := #[(1,124045458574),(2,45371816774),(7,276860908217),(8,276860908217),(9,276860908217)]
def n101101110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110010W
theorem n101101110010V : n101101110010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101110010B) n101101110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[82833882986502149720,8625777321063298145720,-40994103220229887000000,25429951280639667000000,110196455549438557000000,-161056358110717891000000,84766504268798890000000,-16953300853759778000000,0,0,0,0,0,0,0,5699144155731996000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110011W : Witness := #[(4,115438588924),(7,256374274051),(8,256374274051),(9,371812862975)]
def n101101110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110011W
theorem n101101110011V : n101101110011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101110011B) n101101110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[391968878329243160000,7206848723044425000000,-47096466891716802000000,70644700337575203000000,6288121959724965000000,-37685766554202833000000,11383794425705575000000,0,0,0,0,0,0,0,0,5919573101366899000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110010T n101101110011T
theorem n10110111001V : n10110111001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111001B := by
  change _ ∧ n101101110010T.valid _ _ (n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110011T.valid _ _ (n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110010B := by funext i; fin_cases i <;> rfl
  have R : n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110010V,n101101110011V⟩

def n1011011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111000T n10110111001T
theorem n1011011100V : n1011011100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011100B := by
  change _ ∧ n10110111000T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111001T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111000B := by funext i; fin_cases i <;> rfl
  have R : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111000V,n10110111001V⟩

def n10110111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111010W : Witness := #[(0,924870048),(2,412543600972),(5,293265764490),(7,293265764490)]
def n10110111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111010W
theorem n10110111010V : n10110111010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110111010B) n10110111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[10250662145980992000,1405346066184720044160,-5326988391820936000000,0,8978917911390330000000,17957835822780660000000,-26936753734170990000000,8978917911390330000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110110W : Witness := #[(4,101586220795),(7,265609186137),(8,265609186137),(9,367195406932)]
def n101101110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110110W
theorem n101101110110V : n101101110110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101110110B) n101101110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,153085000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[569609246138396800000,7117348572562956000000,-56925095163695703000000,113850190327391406000000,-65770237909162715000000,10756768553262511000000,4308904836365531000000,-3110265322080515000000,0,0,0,0,0,0,0,5846059322499262880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101110110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3424),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101110W : Witness := #[(2,279596087740),(4,32912867694),(5,247116114241),(7,300564763704),(8,53448649463),(9,86361517157)]
def n1011011101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101110W
theorem n1011011101110V : n1011011101110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011011101110B) n1011011101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,183702000000,-306170000000,214319000000,-61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011011101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1399872181013960000,2052983493043760442200,-8207952021706485000000,0,15864783424775214000000,28773042513993518000000,-64312608337357229000000,40723695710035102000000,-9202391370325368000000,0,0,0,0,0,0,1374947896813851880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3424,3456),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111011110W : Witness := #[(4,113561878973),(5,94897026259),(7,289257756104),(8,194360729846),(9,307922608819)]
def n10110111011110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111011110W
theorem n10110111011110V : n10110111011110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111011110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110111011110B) n10110111011110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110111011110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[60677750448479320000,8016814815083798115000,-53416864231442228000000,125537053575169777000000,-154567296191932207000000,172851167424779698000000,-144392386603592423000000,69938196802498843000000,-15378408979906305000000,0,0,0,0,0,0,4902386587389887960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111011110W 30617000000030617000000 30617000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111011110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3424,3456),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111011111W : Witness := #[(4,100633797782),(5,154608308048),(7,317780237494),(8,163171929446),(9,263805727229)]
def n10110111011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111011111W
theorem n10110111011111V : n10110111011111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110111011111B) n10110111011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,30617000000,-183702000000,183702000000,-61234000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110111011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[2866376233375880000,3454729457122984280000,-14463120098859414000000,-1652537580783505000000,56724327607339283000000,-30840970174844899000000,-38732162172067960000000,48461639703421758000000,-16153879901140586000000,0,0,0,0,0,0,4200008774296552360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111011111W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3424,3456),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111011110T n10110111011111T
theorem n1011011101111V : n1011011101111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011101111B := by
  change _ ∧ n10110111011110T.valid _ _ (n1011011101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111011111T.valid _ _ (n1011011101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111011110B := by funext i; fin_cases i <;> rfl
  have R : n1011011101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111011110V,n10110111011111V⟩

def n101101110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011101110T n1011011101111T
theorem n101101110111V : n101101110111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101110111B := by
  change _ ∧ n1011011101110T.valid _ _ (n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101111T.valid _ _ (n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011101110B := by funext i; fin_cases i <;> rfl
  have R : n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011101110V,n1011011101111V⟩

def n10110111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110110T n101101110111T
theorem n10110111011V : n10110111011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111011B := by
  change _ ∧ n101101110110T.valid _ _ (n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110111T.valid _ _ (n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110110B := by funext i; fin_cases i <;> rfl
  have R : n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110110V,n101101110111V⟩

def n1011011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111010T n10110111011T
theorem n1011011101V : n1011011101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011101B := by
  change _ ∧ n10110111010T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111011T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111010B := by funext i; fin_cases i <;> rfl
  have R : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111010V,n10110111011V⟩

def n101101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011100T n1011011101T
theorem n101101110V : n101101110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101110B := by
  change _ ∧ n1011011100T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011100B := by funext i; fin_cases i <;> rfl
  have R : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011100V,n1011011101V⟩

end HTTrees.Section8.CertJ5R5
