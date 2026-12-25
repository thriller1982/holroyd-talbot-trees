module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111010W : Witness := #[(1,262876605614),(2,71244795770),(3,221959532872),(6,221959532872),(8,221959532872)]
def n10111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111010W
theorem n10111010V : n10111010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111010B) n10111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[73916648839810640920,1154685368874592350600,-4614433105851934000000,0,13591470035884048000000,-6795735017942024000000,0,0,0,0,0,0,0,0,0,2736487631588504920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n10111011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011000W : Witness := #[(1,224037509961),(2,220786642029),(3,185058616003),(7,185058616003),(8,185058616003)]
def n10111011000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111011000W
theorem n10111011000V : n10111011000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111011000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111011000B) n10111011000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111011000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[3893515206788232580,4238842830673663159620,-21569873611817362000000,22663758584655404000000,28329698230819255000000,-50993456815474659000000,28329698230819255000000,-5665939646163851000000,0,0,0,0,0,0,0,2332181190441818580000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111011000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011001W : Witness := #[(1,55561750004),(6,314812749999),(8,314812749999),(9,314812749999)]
def n10111011001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111011001W
theorem n10111011001V : n10111011001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111011001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111011001B) n10111011001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111011001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1108841571587822055120,-775223917277165870000,-19277243933438766000000,38554487866877532000000,-9638621966719383000000,19277243933438766000000,-28915865900158149000000,9638621966719383000000,0,0,0,0,0,0,0,5590469016650718280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n1011101100V : n1011101100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011101100B := by
  change _ ∧ n10111011000T.valid _ _ (n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011001T.valid _ _ (n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111011000B := by funext i; fin_cases i <;> rfl
  have R : n1011101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111011000V,n10111011001V⟩

def n10111011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011010W : Witness := #[(4,117427463889),(7,255048357407),(8,255048357407),(9,372475821296)]
def n10111011010T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111011010W
theorem n10111011010V : n10111011010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111011010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111011010B) n10111011010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111011010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[366463890512665760000,7219698844180368000000,-46852893352380714000000,62470524469840952000000,37807553323748409000000,-84660446676129123000000,42639354455540108000000,-7808815558730119000000,0,0,0,0,0,0,0,5930127954722208640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111011010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3904,3968),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011011W : Witness := #[(4,58585531681),(6,294276312213),(8,294276312213),(9,352861843894)]
def n10111011011T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111011011W
theorem n10111011011V : n10111011011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111011011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111011011B) n10111011011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111011011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1121042629883553040000,-1179252367215222690000,-18019715702050842000000,37833144627578861000000,-9009857851025421000000,21607142149005196000000,-32410713223507794000000,10803571074502598000000,0,0,0,0,0,0,0,5617856958741350960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111011011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111011010T n10111011011T
theorem n1011101101V : n1011101101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011101101B := by
  change _ ∧ n10111011010T.valid _ _ (n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011011T.valid _ _ (n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111011010B := by funext i; fin_cases i <;> rfl
  have R : n1011101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111011010V,n10111011011V⟩

def n101110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011101100T n1011101101T
theorem n101110110V : n101110110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101110110B := by
  change _ ∧ n1011101100T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101101T.valid _ _ (n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101100B := by funext i; fin_cases i <;> rfl
  have R : n101110110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101100V,n1011101101V⟩

def n1011101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101110W : Witness := #[(1,31963709041),(6,322678763653),(8,322678763653),(9,322678763653)]
def n1011101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101110W
theorem n1011101110V : n1011101110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011101110B) n1011101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1433109793291182584980,-1559600223425475890000,-19758911413527802000000,39517822827055604000000,0,-9879455706763901000000,0,0,0,0,0,0,0,0,0,5470052146618049500000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011101110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n1011101111W : Witness := #[(4,50689180819),(6,299540546121),(8,299540546121),(9,350229726940)]
def n1011101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011101111W
theorem n1011101111V : n1011101111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011101111B) n1011101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1222304064637024960000,-1373716484244104730000,-18342065801173314000000,38236082251481951000000,1551950649135323000000,-10722983549721980000000,0,0,0,0,0,0,0,0,0,5575951445855429600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n101110111V : n101110111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101110111B := by
  change _ ∧ n1011101110T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101111T.valid _ _ (n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011101110B := by funext i; fin_cases i <;> rfl
  have R : n101110111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011101110V,n1011101111V⟩

def n10111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110110T n101110111T
theorem n10111011V : n10111011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111011B := by
  change _ ∧ n101110110T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110111T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110110B := by funext i; fin_cases i <;> rfl
  have R : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110V,n101110111V⟩

def n1011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111010T n10111011T
theorem n1011101V : n1011101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011101B := by
  change _ ∧ n10111010T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111010B := by funext i; fin_cases i <;> rfl
  have R : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111010V,n10111011V⟩

end HTTrees.Section8.CertJ5R5
