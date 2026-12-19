module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111010W : Witness := #[(1,261236850378),(2,71403282162),(3,222453289153),(6,222453289153),(8,222453289153)]
def n10111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111010W
theorem n10111010V : n10111010T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10111010B) n10111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[32375505546120668840,1157254004461963312360,-4624698064043447000000,0,13621704707994802000000,-6810852353997401000000,0,0,0,0,0,0,0,0,0,2719418140327896840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1280,1344)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110000W : Witness := #[(1,37650967468),(6,320783010844),(8,320783010844),(9,320783010844)]
def n101110110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110000W
theorem n101110110000V : n101110110000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101110110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n101110110000B) n101110110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n101110110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1354959357863387709040,-1272347059692450240000,-19642826886021496000000,39285653772042992000000,-9821413443010748000000,19642826886021496000000,-29464240329032244000000,9821413443010748000000,0,0,0,0,0,0,0,5499073278494626000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1344,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110001W : Witness := #[(4,124757284274),(7,250161810484),(8,250161810484),(9,374919094758)]
def n101110110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110110001W
theorem n101110110001V : n101110110001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101110110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n101110110001B) n101110110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n101110110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[310664482125668740000,7267056813694314000000,-38296020757943140000000,19157918682148826000000,130127204151588628000000,-183721816606354512000000,95690510378971570000000,-19138102075794314000000,0,0,0,0,0,0,0,5969026920586956720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110110001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110110000T n101110110001T
theorem n10111011000V : n10111011000T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10111011000B := by
  change _ ∧ n101110110000T.valid _ _ (n10111011000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110110001T.valid _ _ (n10111011000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110110000B := by funext i; fin_cases i <;> rfl
  have R : n10111011000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110000V,n101110110001V⟩

def n10111011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011001W : Witness := #[(4,42965111388),(6,304689925742),(8,304689925742),(9,347655037129)]
def n10111011001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111011001W
theorem n10111011001V : n10111011001T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10111011001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n10111011001B) n10111011001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n10111011001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1334510820331386880000,-1470650896998269320000,-19972845728221407000000,43892079902450151000000,-17221468348457488000000,26550159804900302000000,-33247925630671558000000,10644154271778593000000,0,0,0,0,0,0,0,5534960221324868360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111011001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111011001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111011000T n10111011001T
theorem n1011101100V : n1011101100T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011101100B := by
  change _ ∧ n10111011000T.valid _ _ (n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011001T.valid _ _ (n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111011000B := by funext i; fin_cases i <;> rfl
  have R : n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111011000V,n10111011001V⟩

def n1011101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101101W : Witness := #[(4,60281397248),(6,293145735168),(8,293145735168),(9,353427132416)]
def n1011101101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101101W
theorem n1011101101V : n1011101101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011101101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011101101B) n1011101101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011101101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1117751499195924480000,-1047735709182689280000,-17950485947277312000000,26925728920915968000000,34308271079084032000000,-43283514052722688000000,10820878513180672000000,0,0,0,0,0,0,0,0,5626856826853949440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101100T n1011101101T
theorem n101110110V : n101110110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101110110B := by
  change _ ∧ n1011101100T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101101T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101100B := by funext i; fin_cases i <;> rfl
  have R : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101100V,n1011101101V⟩

def n1011101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101110W : Witness := #[(4,35330324239),(6,309779783840),(8,309779783840),(9,345110108080)]
def n1011101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101110W
theorem n1011101110V : n1011101110T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011101110B) n1011101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1430080464589392390000,-1657115099895126400000,-20050763820914640000000,43346653253597520000000,-5408542686280400000000,-6239402030061040000000,-1081708537256080000000,0,0,0,0,0,0,0,0,5494442813124387200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101110W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101111W : Witness := #[(4,48333708094),(6,301110861271),(8,301110861271),(9,349444569365)]
def n1011101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101111W
theorem n1011101111V : n1011101111T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 3 n1011101111B) n1011101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 3 n1011101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1267308569987625940000,-1339533802788307160000,-18438222479068414000000,38356278098850826000000,1479833140713998000000,-10698944380248205000000,0,0,0,0,0,0,0,0,0,5563451077729066600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101110T n1011101111T
theorem n101110111V : n101110111T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n101110111B := by
  change _ ∧ n1011101110T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101111T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101110B := by funext i; fin_cases i <;> rfl
  have R : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101110V,n1011101111V⟩

def n10111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110110T n101110111T
theorem n10111011V : n10111011T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n10111011B := by
  change _ ∧ n101110110T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110111T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110110B := by funext i; fin_cases i <;> rfl
  have R : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110V,n101110111V⟩

def n1011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111010T n10111011T
theorem n1011101V : n1011101T.valid (certificateCheck System.j5 3 atomColumns) (orderRequired System.j5) n1011101B := by
  change _ ∧ n10111010T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111010B := by funext i; fin_cases i <;> rfl
  have R : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111010V,n10111011V⟩

end HTTrees.Section8.CertJ5R4
