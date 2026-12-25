module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101000W : Witness := #[(4,117042071628),(7,255305285581),(8,255305285581),(9,372347357209)]
def n10111101000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101000W
theorem n10111101000V : n10111101000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111101000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111101000B) n10111101000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111101000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[371406094066404520000,7217208824782047000000,-54716773500434339000000,113017024107903154000000,-82400024107933771000000,51133296393399863000000,-31266727714533908000000,7816681928633477000000,0,0,0,0,0,0,0,5928082698547335560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101001W : Witness := #[(4,137922276194),(7,241385149204),(8,241385149204),(9,379307425398)]
def n10111101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101001W
theorem n10111101001V : n10111101001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111101001B) n10111101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-122468000000,336787000000,-336787000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[103641969949350960000,7352115826489434000000,-40120168348841510000000,42232847584504152000000,68621896972085282000000,-112964831651158490000000,58066277217052830000000,-11613255443410566000000,0,0,0,0,0,0,0,6038892830573494320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111101000T n10111101001T
theorem n1011110100V : n1011110100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011110100B := by
  change _ ∧ n10111101000T.valid _ _ (n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111101001T.valid _ _ (n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111101000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101000V,n10111101001V⟩

def n1011110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110101W : Witness := #[(0,367321395222),(4,316339302389),(9,316339302389)]
def n1011110101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110101W
theorem n1011110101V : n1011110101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011110101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011110101B) n1011110101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011110101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1199057914341221348000,-5114674459305987000000,0,19370720842488026000000,-19370720842488026000000,19370720842488026000000,-9685360421244013000000,0,0,0,0,0,0,0,0,5036387419046886760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110100T n1011110101T
theorem n101111010V : n101111010T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101111010B := by
  change _ ∧ n1011110100T.valid _ _ (n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110101T.valid _ _ (n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110100B := by funext i; fin_cases i <;> rfl
  have R : n101111010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100V,n1011110101V⟩

def n101111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011W : Witness := #[(0,355221911776),(4,322389044112),(9,322389044112)]
def n101111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111011W
theorem n101111011V : n101111011T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101111011B) n101111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-91851000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1010028483030270784000,-4626962430822896000000,9870585363577104000000,-29611756090731312000000,69094097545039728000000,-49352926817885520000000,9870585363577104000000,0,0,0,0,0,0,0,0,5132704389060094080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111010T n101111011T
theorem n10111101V : n10111101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111101B := by
  change _ ∧ n101111010T.valid _ _ (n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111011T.valid _ _ (n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111010B := by funext i; fin_cases i <;> rfl
  have R : n10111101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010V,n101111011V⟩

end HTTrees.Section8.CertJ5R5
