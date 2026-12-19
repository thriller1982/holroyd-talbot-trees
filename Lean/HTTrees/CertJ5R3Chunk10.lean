module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3648),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100000W : Witness := #[(4,118233207547),(7,254511194969),(8,254511194969),(9,372744402516)]
def n10111100000T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100000W
theorem n10111100000V : n10111100000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111100000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111100000B) n10111100000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111100000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[428530095817782460000,7224904753967628000000,-50374161653661737000000,84611107769158853000000,-22824630743664744000000,0,-15584738512731746000000,7792369256365873000000,0,0,0,0,0,0,0,5934403993352833440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111100001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3648,3712),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100001W : Witness := #[(4,140371433863),(7,239752377424),(8,239752377424),(9,380123811288)]
def n10111100001T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111100001W
theorem n10111100001V : n10111100001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111100001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111100001B) n10111100001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,244936000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111100001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[158189440336299340000,7367939834195304000000,-36702492697953040000000,17723743428157736000000,122468000000000000000000,-160425498539590608000000,72872250730204696000000,-11638250730204696000000,0,0,0,0,0,0,0,6051890379706441920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111100001W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111100000T n10111100001T
theorem n1011110000V : n1011110000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011110000B := by
  change _ ∧ n10111100000T.valid _ _ (n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111100001T.valid _ _ (n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111100000B := by funext i; fin_cases i <;> rfl
  have R : n1011110000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100000V,n10111100001V⟩

def n1011110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110001W : Witness := #[(4,144007096225),(7,237328602516),(8,237328602516),(9,381335698742)]
def n1011110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110001W
theorem n1011110001V : n1011110001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011110001B) n1011110001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011110001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[113792597878234500000,7391429848716186000000,-43597738939394232000000,58130318585858976000000,32168840707070512000000,-61234000000000000000000,18941644911616186000000,0,0,0,0,0,0,0,0,6071184645959583280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110001W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110000T n1011110001T
theorem n101111000V : n101111000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101111000B := by
  change _ ∧ n1011110000T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110001T.valid _ _ (n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110000B := by funext i; fin_cases i <;> rfl
  have R : n101111000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110000V,n1011110001V⟩

def n1011110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110010W : Witness := #[(4,144007096225),(7,237328602516),(8,237328602516),(9,381335698742)]
def n1011110010T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110010W
theorem n1011110010V : n1011110010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011110010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011110010B) n1011110010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011110010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[113792597878234500000,7391429848716186000000,-43597738939394232000000,58130318585858976000000,32168840707070512000000,-61234000000000000000000,18941644911616186000000,0,0,0,0,0,0,0,0,6071184645959583280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110010W 30616999999969383000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011W : Witness := #[(0,339721140466),(4,330139429767),(9,330139429767)]
def n1011110011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011110011W
theorem n1011110011V : n1011110011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011110011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011110011B) n1011110011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,30617000000,-122468000000,306170000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011110011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[970018534328572024000,-4002149590473761000000,10107878921176239000000,-40431515684704956000000,101078789211762390000000,-80863031369409912000000,20215757842352478000000,0,0,0,0,0,0,0,0,5256097039011644280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011110011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011110010T n1011110011T
theorem n101111001V : n101111001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101111001B := by
  change _ ∧ n1011110010T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011110011T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011110010B := by funext i; fin_cases i <;> rfl
  have R : n101111001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110010V,n1011110011V⟩

def n10111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101111000T n101111001T
theorem n10111100V : n10111100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111100B := by
  change _ ∧ n101111000T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111001T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101111000B := by funext i; fin_cases i <;> rfl
  have R : n10111100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111000V,n101111001V⟩

def n10111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101W : Witness := #[(0,358085635579),(4,320957182211),(9,320957182211)]
def n10111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10111101W
theorem n10111101V : n10111101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10111101B) n10111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1251303171949312946000,-4742394841726430000000,0,9826746047754187000000,9826746047754187000000,-9826746047754187000000,0,0,0,0,0,0,0,0,0,5109907944832177240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10111101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111100T n10111101T
theorem n1011110V : n1011110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011110B := by
  change _ ∧ n10111100T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111101T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111100B := by funext i; fin_cases i <;> rfl
  have R : n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100V,n10111101V⟩

def n1011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111W : Witness := #[(0,358085635579),(4,320957182211),(9,320957182211)]
def n1011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011111W
theorem n1011111V : n1011111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011111B) n1011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1251303171949312946000,-4742394841726430000000,0,9826746047754187000000,9826746047754187000000,-9826746047754187000000,0,0,0,0,0,0,0,0,0,5109907944832177240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011110T n1011111T
theorem n101111V : n101111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101111B := by
  change _ ∧ n1011110T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011111T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011110B := by funext i; fin_cases i <;> rfl
  have R : n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110V,n1011111V⟩

end HTTrees.Section8.CertJ5R3
