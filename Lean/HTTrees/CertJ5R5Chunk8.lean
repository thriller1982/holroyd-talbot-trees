module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111100W : Witness := #[(4,117427463889),(7,255048357407),(8,255048357407),(9,372475821296)]
def n10110111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111100W
theorem n10110111100V : n10110111100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110111100B) n10110111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[366463890512665760000,7219698844180368000000,-46852893352380714000000,62470524469840952000000,37807553323748409000000,-84660446676129123000000,42639354455540108000000,-7808815558730119000000,0,0,0,0,0,0,0,5930127954722208640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n101101111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111010W : Witness := #[(4,114545360665),(7,256969759556),(8,256969759556),(9,371515120222)]
def n101101111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111010W
theorem n101101111010V : n101101111010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101111010B) n101101111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,0,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[403423482696427600000,7201077575263026000000,-47205858769956312000000,74315823462445390000000,-7867643128326052000000,-16588858769956312000000,-2653462794206714000000,3507035307510922000000,0,0,0,0,0,0,0,5914832786635226480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
def n101101111011W : Witness := #[(4,115682267177),(7,256211821882),(8,256211821882),(9,371894089059)]
def n101101111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111011W
theorem n101101111011V : n101101111011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101111011B) n101101111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-122468000000,244936000000,-214319000000,61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[388843990648462680000,7208423128230597000000,-54911061453928358000000,124750248206734328000000,-131833936155050746000000,130312437350561194000000,-87548406623597015000000,22772562649438806000000,0,0,0,0,0,0,0,5920866288854089560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n10110111101V : n10110111101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111101B := by
  change _ ∧ n101101111010T.valid _ _ (n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111011T.valid _ _ (n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111010B := by funext i; fin_cases i <;> rfl
  have R : n10110111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111010V,n101101111011V⟩

def n1011011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111100T n10110111101T
theorem n1011011110V : n1011011110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011110B := by
  change _ ∧ n10110111100T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111101T.valid _ _ (n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111100B := by funext i; fin_cases i <;> rfl
  have R : n1011011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111100V,n10110111101V⟩

def n101101111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111100W : Witness := #[(4,112109840384),(7,258593439744),(8,258593439744),(9,370703280128)]
def n101101111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111100W
theorem n101101111100V : n101101111100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101111100B) n101101111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[434656172621250560000,7185341678721024000000,-55421487412494336000000,114275441808025600000000,-75741086463383552000000,28236954395531264000000,-7917355344642048000000,0,0,0,0,0,0,0,0,5901907610393067520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(1984,2016)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110100W : Witness := #[(4,98409327121),(7,267727115253),(8,267727115253),(9,366136442374)]
def n10110111110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111110100W
theorem n10110111110100V : n10110111110100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110111110100B) n10110111110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,642957000000,-1071595000000,1071595000000,-642957000000,214319000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-122468000000,91851000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110111110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[610349179952202640000,7096822662535242000000,-65576008701608808000000,175150021210186778000000,-231687034806404615000000,242055040244879503000000,-179492029911734352000000,78957012508547353000000,-16394002175402202000000,0,0,0,0,0,0,5829199717205674160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111110100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110101W : Witness := #[(0,193633469684),(4,235481585968),(5,167701679190),(7,167701679190),(9,235481585968)]
def n10110111110101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111110101W
theorem n10110111110101V : n10110111110101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111110101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10110111110101B) n10110111110101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-91851000000,0,61234000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10110111110101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[8133294698813256000,2255701869293678150000,-10269044623520460000000,2075217405822026000000,34957568682205432000000,-21629219152746768000000,-25672611558801150000000,34957568682205432000000,-12344262029342486000000,0,0,0,0,0,0,3749064653142773120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111110101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3488),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111110100T n10110111110101T
theorem n1011011111010V : n1011011111010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011111010B := by
  change _ ∧ n10110111110100T.valid _ _ (n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111110101T.valid _ _ (n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111110100B := by funext i; fin_cases i <;> rfl
  have R : n1011011111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111110100V,n10110111110101V⟩

def n1011011111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3488,3520),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111011W : Witness := #[(0,199869236980),(4,243182851840),(5,156882529670),(7,156882529670),(9,243182851840)]
def n1011011111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111011W
theorem n1011011111011V : n1011011111011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011011111011B) n1011011111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,183702000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011011111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[7325486047576520000,1980523838287064950000,-9606544821812780000000,5284513927757780000000,20892863573801670000000,-3359547860352220000000,-28102343568965010000000,24978845088234730000000,-7445529374785280000000,0,0,0,0,0,0,3871675274888345600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011111010T n1011011111011T
theorem n101101111101V : n101101111101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101111101B := by
  change _ ∧ n1011011111010T.valid _ _ (n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111011T.valid _ _ (n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011111010B := by funext i; fin_cases i <;> rfl
  have R : n101101111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111010V,n1011011111011V⟩

def n10110111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111100T n101101111101T
theorem n10110111110V : n10110111110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111110B := by
  change _ ∧ n101101111100T.valid _ _ (n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111101T.valid _ _ (n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111100B := by funext i; fin_cases i <;> rfl
  have R : n10110111110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111100V,n101101111101V⟩

def n101101111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111110W : Witness := #[(4,113085629832),(7,257942913445),(8,257942913445),(9,371028543277)]
def n101101111110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111110W
theorem n101101111110V : n101101111110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101111110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101111110B) n101101111110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101111110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[422142817875063880000,7191646254338091000000,-63179505447564520000000,164873449076043988000000,-199925544528392592000000,175260477261743020000000,-92823752723721026000000,19257219090457474000000,0,0,0,0,0,0,0,5907086072946192680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111W : Witness := #[(0,367321395222),(4,316339302389),(9,316339302389)]
def n101101111111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111111W
theorem n101101111111V : n101101111111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101111111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101101111111B) n101101111111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101101111111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1199057914341221348000,-5114674459305987000000,0,19370720842488026000000,-19370720842488026000000,19370720842488026000000,-9685360421244013000000,0,0,0,0,0,0,0,0,5036387419046886760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111110T n101101111111T
theorem n10110111111V : n10110111111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10110111111B := by
  change _ ∧ n101101111110T.valid _ _ (n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111T.valid _ _ (n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111110B := by funext i; fin_cases i <;> rfl
  have R : n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111110V,n101101111111V⟩

def n1011011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111110T n10110111111T
theorem n1011011111V : n1011011111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011011111B := by
  change _ ∧ n10110111110T.valid _ _ (n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111T.valid _ _ (n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111110B := by funext i; fin_cases i <;> rfl
  have R : n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111110V,n10110111111V⟩

def n101101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011110T n1011011111T
theorem n101101111V : n101101111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101101111B := by
  change _ ∧ n1011011110T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011110B := by funext i; fin_cases i <;> rfl
  have R : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011110V,n1011011111V⟩

end HTTrees.Section8.CertJ5R5
