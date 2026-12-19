module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111000000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000000W : Witness := #[(0,1008995824),(2,402283836451),(5,298353583863),(7,298353583863)]
def n111000000T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000000W
theorem n111000000V : n111000000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n111000000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n111000000B) n111000000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n111000000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[11183057901913696000,1177629312013362799780,-5952659133646675000000,9134691677133471000000,-9134691677133471000000,18269383354266942000000,-9134691677133471000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000100W : Witness := #[(0,147772786086),(4,203822537825),(5,222291069132),(7,222291069132),(9,203822537825)]
def n11100000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100000100W
theorem n11100000100V : n11100000100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n11100000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n11100000100B) n11100000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n11100000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[36898052861706444000,3884187968734373820000,-26092640608404938000000,62969797428906669000000,-76016117733109138000000,65231601521012345000000,-33463977295045801000000,6805885663614444000000,0,0,0,0,0,0,0,3245026013105773000000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100000100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100000100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000101W : Witness := #[(0,368486050777),(4,315756974612),(9,315756974612)]
def n11100000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100000101W
theorem n11100000101V : n11100000101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n11100000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n11100000101B) n11100000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n11100000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1603954502873004298000,-5161619977735013000000,-9667531291695604000000,38670125166782416000000,0,-48337656458478020000000,38670125166782416000000,-9667531291695604000000,0,0,0,0,0,0,0,5027116271681714080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100000101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110000010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100000100T n11100000101T
theorem n1110000010V : n1110000010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1110000010B := by
  change _ ∧ n11100000100T.valid _ _ (n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100000101T.valid _ _ (n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100000100B := by funext i; fin_cases i <;> rfl
  have R : n1110000010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100000100V,n11100000101V⟩

def n1110000011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000011W : Witness := #[(0,322562907212),(4,338718546394),(9,338718546394)]
def n1110000011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110000011W
theorem n1110000011V : n1110000011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1110000011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1110000011B) n1110000011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,581723000000,-612340000000,306170000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1110000011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[914620839619003928000,7060018789590196000000,-72593820144615686000000,197040368963956862000000,-207410914698901960000000,103705457349450980000000,-20741091469890196000000,0,0,0,0,0,0,0,0,5392683782171450960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110000011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110000011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110000010T n1110000011T
theorem n111000001V : n111000001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n111000001B := by
  change _ ∧ n1110000010T.valid _ _ (n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110000011T.valid _ _ (n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110000010B := by funext i; fin_cases i <;> rfl
  have R : n111000001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000010V,n1110000011V⟩

def n11100000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000000T n111000001T
theorem n11100000V : n11100000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n11100000B := by
  change _ ∧ n111000000T.valid _ _ (n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000001T.valid _ _ (n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000000B := by funext i; fin_cases i <;> rfl
  have R : n11100000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000000V,n111000001V⟩

end HTTrees.Section8.CertJ5R1
