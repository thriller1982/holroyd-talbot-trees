module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011010111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3232),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111000W : Witness := #[(4,103500279878),(5,176519246285),(7,323172895509),(8,146653649225),(9,250153929103)]
def n1011010111000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111000W
theorem n1011010111000V : n1011010111000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010111000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011010111000B) n1011010111000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-30617000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-336787000000,214319000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011010111000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[10812669400671560000,8388674402901087475000,-57557568669900333000000,146176671842745387000000,-183945071429047614000000,130858746148052285000000,-22469325281025946000000,-25193658847075334000000,9894584541799053000000,0,0,0,0,0,0,3982660680620206520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010111000W 30617000000000000000000 30617000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011010111000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011010111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3232,3264),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111001W : Witness := #[(4,112054603915),(5,140910530036),(7,305600440735),(8,164689910700),(9,276744514614)]
def n1011010111001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111001W
theorem n1011010111001V : n1011010111001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010111001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011010111001B) n1011010111001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,122468000000,-398021000000,398021000000,-183702000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011010111001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[44932583037993800000,8189977719026660860000,-52397779171413328000000,110410494044322509000000,-85667010090257638000000,12267379957267081000000,42469987699833514000000,-36439641133735633000000,8473086803936838000000,0,0,0,0,0,0,4406005138047155760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010111001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011010111001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011010111000T n1011010111001T
theorem n101101011100V : n101101011100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101011100B := by
  change _ ∧ n1011010111000T.valid _ _ (n101101011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010111001T.valid _ _ (n101101011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011010111000B := by funext i; fin_cases i <;> rfl
  have R : n101101011100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011010111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010111000V,n1011010111001V⟩

def n101101011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011101W : Witness := #[(0,148938770914),(4,207777465351),(5,217753149192),(7,217753149192),(9,207777465351)]
def n101101011101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011101W
theorem n101101011101V : n101101011101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101011101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101011101B) n101101011101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-306170000000,122468000000,30617000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101101011101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[18757176314643076000,3834143312396003920000,-26056941650926062000000,63920652078675567000000,-76949122904138598000000,58780831470663588000000,-20306270018594289000000,305425512159897000000,0,0,0,0,0,0,0,3307991781458814840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011100T n101101011101T
theorem n10110101110V : n10110101110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110101110B := by
  change _ ∧ n101101011100T.valid _ _ (n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011101T.valid _ _ (n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011100B := by funext i; fin_cases i <;> rfl
  have R : n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011100V,n101101011101V⟩

def n10110101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101111W : Witness := #[(0,166446630061),(4,231511427305),(5,185265257664),(7,185265257664),(9,231511427305)]
def n10110101111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110101111W
theorem n10110101111V : n10110101111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110101111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110101111B) n10110101111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-30617000000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110101111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[26385047534528194000,3106624010878818640000,-18432718157594561000000,28352741479188740000000,4256347418000191000000,-26936822503290243000000,21264556109391555000000,-7088185369797185000000,0,0,0,0,0,0,0,3685856392294536200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110101111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011010111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110101110T n10110101111T
theorem n1011010111V : n1011010111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010111B := by
  change _ ∧ n10110101110T.valid _ _ (n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101111T.valid _ _ (n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110101110B := by funext i; fin_cases i <;> rfl
  have R : n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110101110V,n10110101111V⟩

end HTTrees.Section8.CertJ5R1
