module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111000W : Witness := #[(2,403466665545),(3,4267740417),(5,291865056603),(7,296132797019),(8,4267740417)]
def n10110111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111000W
theorem n10110111000V : n10110111000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111000B) n10110111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[62719396006698720000,1645203061787162930100,-6303118427059337000000,1306654083472890000000,7760043762857833000000,18786722734397891000000,-27330758947339458000000,9066697846330723000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111000W 30617000000030617000000 30617000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n101101110010V : n101101110010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101110010B) n101101110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101110010B = Mat := by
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
def n101101110011W : Witness := #[(1,132621494877),(2,2654425191),(7,288241359977),(8,288241359977),(9,288241359977)]
def n101101110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110011W
theorem n101101110011V : n101101110011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101110011B) n101101110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[44969023819895405060,9615949253069300131980,-52869243774422007000000,79425771465742281000000,-8825085718415809000000,-26475257155247427000000,8825085718415809000000,0,0,0,0,0,0,0,0,5969605158516917740000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n10110111001V : n10110111001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111001B := by
  change _ ∧ n101101110010T.valid _ _ (n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110011T.valid _ _ (n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110010B := by funext i; fin_cases i <;> rfl
  have R : n10110111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110010V,n101101110011V⟩

def n1011011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111000T n10110111001T
theorem n1011011100V : n1011011100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011100B := by
  change _ ∧ n10110111000T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111001T.valid _ _ (n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111000B := by funext i; fin_cases i <;> rfl
  have R : n1011011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111000V,n10110111001V⟩

def n10110111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111010W : Witness := #[(2,402095044048),(3,4036043809),(5,292898412262),(7,296934456071),(8,4036043809)]
def n10110111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111010W
theorem n10110111010V : n10110111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111010B) n10110111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[59314345584073440000,1560690805286312861440,-5747968966133845000000,0,9091242241525807000000,18182484483051614000000,-27273726724577421000000,9091242241525807000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n101101110110W : Witness := #[(2,233534848476),(4,45255938097),(5,222897554343),(7,299616943224),(8,76719388881),(9,121975326978)]
def n101101110110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101110110W
theorem n101101110110V : n101101110110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101110110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101110110B) n101101110110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,153085000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101110110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[7576494901375839000,4506033047713276319280,-22941195092436609000000,26060390989854447000000,17561102096481630000000,-27601354964811159000000,10017941118813450000000,-1385601056715849000000,0,0,0,0,0,0,0,1941949664764421520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101110110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n1011011101110W : Witness := #[(2,271310002346),(4,30723352970),(5,247689342264),(7,304977544659),(8,57288202395),(9,88011555365)]
def n1011011101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101110W
theorem n1011011101110V : n1011011101110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011101110B) n1011011101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,183702000000,-306170000000,214319000000,-61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[34379683420667390000,2191883712028997687880,-8614303735094009000000,0,16167898743661230000000,29078487002845568000000,-65174928829149992000000,41298187842902605000000,-9337497484824603000000,0,0,0,0,0,0,1401217891117306600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n1011011101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3424,3456),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101111W : Witness := #[(2,267085593882),(4,34113550170),(5,246497019764),(7,303728108514),(8,57231088750),(9,91344638920)]
def n1011011101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011101111W
theorem n1011011101111V : n1011011101111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011101111B) n1011011101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[2344554257298790000,2282093121543995053960,-8668883124602332000000,-6502544688559498000000,49292916301679330000000,-37196973993492552000000,909147068932218000000,8390096429440920000000,-2796698809813640000000,0,0,0,0,0,0,1454283381103092800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011101111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011101110T n1011011101111T
theorem n101101110111V : n101101110111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101110111B := by
  change _ ∧ n1011011101110T.valid _ _ (n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101111T.valid _ _ (n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011101110B := by funext i; fin_cases i <;> rfl
  have R : n101101110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011101110V,n1011011101111V⟩

def n10110111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101110110T n101101110111T
theorem n10110111011V : n10110111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111011B := by
  change _ ∧ n101101110110T.valid _ _ (n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101110111T.valid _ _ (n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101110110B := by funext i; fin_cases i <;> rfl
  have R : n10110111011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110110V,n101101110111V⟩

def n1011011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111010T n10110111011T
theorem n1011011101V : n1011011101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011101B := by
  change _ ∧ n10110111010T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111011T.valid _ _ (n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111010B := by funext i; fin_cases i <;> rfl
  have R : n1011011101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111010V,n10110111011V⟩

def n101101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011100T n1011011101T
theorem n101101110V : n101101110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101110B := by
  change _ ∧ n1011011100T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011101T.valid _ _ (n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011100B := by funext i; fin_cases i <;> rfl
  have R : n101101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011100V,n1011011101V⟩

end HTTrees.Section8.CertJ5R6
