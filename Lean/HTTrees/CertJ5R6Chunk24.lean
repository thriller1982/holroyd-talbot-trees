module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11100010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3392),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010000W : Witness := #[(0,5348621027),(2,403958846581),(5,295346266196),(7,295346266196)]
def n11100010000T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010000W
theorem n11100010000V : n11100010000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010000B) n11100010000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[59280660254084558000,1552343261627868926180,-5717225258475387000000,0,9042616632122932000000,18085233264245864000000,-27127849896368796000000,9042616632122932000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

def n1110001000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3424),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000100W : Witness := #[(2,269050732910),(4,30784349104),(5,247833555020),(7,305738041301),(8,57904486281),(9,88688835385)]
def n1110001000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001000100W
theorem n1110001000100V : n1110001000100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1110001000100B) n1110001000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,0,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1110001000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[37270748680649848000,2216136965326472299800,-8711175275054587000000,0,16292316437895270000000,29953353349768020000000,-67124380816770974000000,42315660323115663000000,-9360781610512717000000,0,0,0,0,0,0,1412000757950923400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001000100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001000100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3424,3456),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000101W : Witness := #[(2,255657715451),(4,34745829289),(5,249139923596),(7,307996849855),(8,58856926260),(9,93602755549)]
def n1110001000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001000101W
theorem n1110001000101V : n1110001000101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1110001000101B) n1110001000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,30617000000,30617000000,30617000000,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1110001000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[5562093856830943000,2469982067111133954780,-9230384318755383000000,-6564103985366802000000,50015533326696408000000,-36655945152700827000000,-1295193258603290000000,9661319755272512000000,-2865835566643733000000,0,0,0,0,0,0,1490234494654741160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001000101W 30617000000000000000000 30617000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110001000100T n1110001000101T
theorem n111000100010V : n111000100010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000100010B := by
  change _ ∧ n1110001000100T.valid _ _ (n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001000101T.valid _ _ (n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110001000100B := by funext i; fin_cases i <;> rfl
  have R : n111000100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000100V,n1110001000101V⟩

def n111000100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2112,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100011W : Witness := #[(4,125609374507),(5,33613415936),(7,260798222307),(8,227184806371),(9,352794180878)]
def n111000100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000100011W
theorem n111000100011V : n111000100011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000100011B) n111000100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,459255000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[101057408763405509000,11424974035352101640000,-73822997743736287000000,154037632366752471000000,-118252413457977976000000,46780994359478494000000,-9772357480229214000000,0,0,0,0,0,0,0,0,5616779706689697520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000100011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3392,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000100010T n111000100011T
theorem n11100010001V : n11100010001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010001B := by
  change _ ∧ n111000100010T.valid _ _ (n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000100011T.valid _ _ (n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000100010B := by funext i; fin_cases i <;> rfl
  have R : n11100010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100010V,n111000100011V⟩

def n1110001000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010000T n11100010001T
theorem n1110001000V : n1110001000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001000B := by
  change _ ∧ n11100010000T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010001T.valid _ _ (n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010000B := by funext i; fin_cases i <;> rfl
  have R : n1110001000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010000V,n11100010001V⟩

def n1110001001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(2176,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001W : Witness := #[(0,236939936528),(4,271637339254),(5,109892692482),(7,109892692482),(9,271637339254)]
def n1110001001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001001W
theorem n1110001001V : n1110001001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1110001001B) n1110001001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-30617000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-183702000000,459255000000,-428638000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1110001001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[84999844472550810000,8749977813341627680000,-56629491627081096000000,121386221673374376000000,-99611162994549082000000,36441984232752732000000,-4952135850218324000000,0,0,0,0,0,0,0,0,4324694616288653360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n111000100V : n111000100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000100B := by
  change _ ∧ n1110001000T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001001T.valid _ _ (n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001000B := by funext i; fin_cases i <;> rfl
  have R : n111000100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000V,n1110001001V⟩

end HTTrees.Section8.CertJ5R6
