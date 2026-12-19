module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11100010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010000W : Witness := #[(0,170374413298),(4,220814155116),(5,193998638234),(7,193998638234),(9,220814155116)]
def n11100010000T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010000W
theorem n11100010000V : n11100010000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100010000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n11100010000B) n11100010000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n11100010000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[18726230304790372000,3102653645299619040000,-18639979600807328000000,33803334935932860000000,-21103011641935910000000,18639979600807328000000,-17818968920431134000000,5939656306810378000000,0,0,0,0,0,0,0,3515546833337017440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010000W 30616999999938766000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010001W : Witness := #[(0,365714572707),(4,317142713646),(9,317142713646)]
def n11100010001T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010001W
theorem n11100010001V : n11100010001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100010001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n11100010001B) n11100010001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n11100010001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1368153801518193558000,-5049905853969801000000,0,0,58259750782197492000000,-87389626173296238000000,48549792318497910000000,-9709958463699582000000,0,0,0,0,0,0,0,5049178401123782640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010000T n11100010001T
theorem n1110001000V : n1110001000T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110001000B := by
  change _ ∧ n11100010000T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010001T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010000B := by funext i; fin_cases i <;> rfl
  have R : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010000V,n11100010001V⟩

def n1110001001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001W : Witness := #[(0,320940260808),(4,339529869596),(9,339529869596)]
def n1110001001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001001W
theorem n1110001001V : n1110001001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110001001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1110001001B) n1110001001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,459255000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1110001001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[682356232894585312000,7150265514641464000000,-62372316104524392000000,155930790261310980000000,-145535404243890248000000,62372316104524392000000,-10395386017420732000000,0,0,0,0,0,0,0,0,5405600729058780640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110001000T n1110001001T
theorem n111000100V : n111000100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n111000100B := by
  change _ ∧ n1110001000T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001001T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001000B := by funext i; fin_cases i <;> rfl
  have R : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000V,n1110001001V⟩

def n111000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101W : Witness := #[(0,369128647655),(4,315435676172),(9,315435676172)]
def n111000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101W
theorem n111000101V : n111000101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n111000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n111000101B) n111000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n111000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1420446381775021830000,-5187522094011259000000,0,9657694097358124000000,19315388194716248000000,-28973082292074372000000,9657694097358124000000,0,0,0,0,0,0,0,0,5022000930626224480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000100T n111000101T
theorem n11100010V : n11100010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100010B := by
  change _ ∧ n111000100T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100V,n111000101V⟩

def n11100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011W : Witness := #[(0,314277571320),(4,342861214340),(9,342861214340)]
def n11100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100011W
theorem n11100011V : n11100011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n11100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n11100011B) n11100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-153085000000,336787000000,-244936000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n11100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[580305390401608480000,7520824315895560000000,-52486908997238900000000,115471199793925580000000,-83979054395582240000000,20994763598895560000000,0,0,0,0,0,0,0,0,0,5458638535712845600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100010T n11100011T
theorem n1110001V : n1110001T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1110001B := by
  change _ ∧ n11100010T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100011T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100010B := by funext i; fin_cases i <;> rfl
  have R : n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010V,n11100011V⟩

end HTTrees.Section8.CertJ5R3
