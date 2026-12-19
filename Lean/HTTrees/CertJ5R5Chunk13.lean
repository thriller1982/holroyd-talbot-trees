module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R5

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3904),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110000W : Witness := #[(4,125215635243),(7,249856243171),(8,249856243171),(9,375071878414)]
def n10111110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111110000W
theorem n10111110000V : n10111110000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111110000B) n10111110000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111110000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[266589731018671120000,7270018219298562000000,-45899091582999042000000,65032515881566987000000,26783272895734452000000,-72682364478733494000000,38249242985832535000000,-7649848597166507000000,0,0,0,0,0,0,0,5971459364728747760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111110000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n10111110001W : Witness := #[(4,67860845777),(6,288092769482),(8,288092769482),(9,355953615259)]
def n10111110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111110001W
theorem n10111110001V : n10111110001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111110001B) n10111110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1002097609635686680000,-950828403109853660000,-17641072646460788000000,39437536323230394000000,-15053622868693621000000,28029550222232833000000,-34772391030308818000000,10898231838384803000000,0,0,0,0,0,0,0,5667080555960097560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111110001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011111000V : n1011111000T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011111000B := by
  change _ ∧ n10111110000T.valid _ _ (n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111110001T.valid _ _ (n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111110000B := by funext i; fin_cases i <;> rfl
  have R : n1011111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111110000V,n10111110001V⟩

def n1011111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,3968),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111001W : Witness := #[(0,355221911776),(4,322389044112),(9,322389044112)]
def n1011111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011111001W
theorem n1011111001V : n1011111001T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n1011111001B) n1011111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-153085000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-91851000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n1011111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1010028483030270784000,-4626962430822896000000,9870585363577104000000,-29611756090731312000000,69094097545039728000000,-49352926817885520000000,9870585363577104000000,0,0,0,0,0,0,0,0,5132704389060094080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n101111100V : n101111100T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101111100B := by
  change _ ∧ n1011111000T.valid _ _ (n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011111001T.valid _ _ (n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011111000B := by funext i; fin_cases i <;> rfl
  have R : n101111100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111000V,n1011111001V⟩

def n101111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3968,4096),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111101W : Witness := #[(0,367321395222),(4,316339302389),(9,316339302389)]
def n101111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101111101W
theorem n101111101V : n101111101T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n101111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n101111101B) n101111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n101111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1199057914341221348000,-5114674459305987000000,0,19370720842488026000000,-19370720842488026000000,19370720842488026000000,-9685360421244013000000,0,0,0,0,0,0,0,0,5036387419046886760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101111101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111100T n101111101T
theorem n10111110V : n10111110T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111110B := by
  change _ ∧ n101111100T.valid _ _ (n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111101T.valid _ _ (n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111100B := by funext i; fin_cases i <;> rfl
  have R : n10111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111100V,n101111101V⟩

def n10111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111111W : Witness := #[(0,359848682460),(4,320075658770),(9,320075658770)]
def n10111111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111111W
theorem n10111111V : n10111111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n10111111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 4 n10111111B) n10111111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,21584985000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27249130000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 4 n10111111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1082312216059537640000,-4813460616938910000000,9799756444561090000000,-19599512889122180000000,39199025778244360000000,-19599512889122180000000,0,0,0,0,0,0,0,0,0,5095873351171766800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n1011111V : n1011111T.valid (certificateCheck System.j5 4 atomColumns) (orderRequired System.j5) n1011111B := by
  change _ ∧ n10111110T.valid _ _ (n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111111T.valid _ _ (n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111110B := by funext i; fin_cases i <;> rfl
  have R : n1011111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111110V,n10111111V⟩

end HTTrees.Section8.CertJ5R5
