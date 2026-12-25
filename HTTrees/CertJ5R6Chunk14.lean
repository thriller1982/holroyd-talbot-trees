module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111111111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3568,3576),(2016,2032)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111111100W : Witness := #[(4,89717945549),(7,273521369634),(8,273521369634),(9,363239315183)]
def n10110111111111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110111111111100W
theorem n10110111111111100V : n10110111111111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n10110111111111100B) n10110111111111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-153085000000,826659000000,-1714552000000,2143190000000,-1714552000000,857276000000,-244936000000,30617000000,0,0,0,0,0],#[0,30617000000,0,0,-214319000000,857276000000,-1714552000000,2143190000000,-1714552000000,857276000000,-244936000000,30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n10110111111111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[697083901673655563000,7040667646192089000000,-75369633966757602000000,214853883029851916000000,-253979007561399073000000,117241652837178492000000,94999056611262670000000,-178876815109567429000000,123002883029851916000000,-47499528305631335000000,8374403774084178000000,0,0,0,0,5783075018738113720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110111111111100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110111111111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111111010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3576,3584),(2016,2024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111111010W : Witness := #[(4,88781756294),(7,274145495804),(8,274145495804),(9,362927252098)]
def n101101111111111010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111111111010W
theorem n101101111111111010V : n101101111111111010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111111010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111111111010B) n101101111111111010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-183702000000,612340000000,-857276000000,428638000000,428638000000,-857276000000,612340000000,-214319000000,30617000000,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-30617000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111111111010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[709347400164754378000,7034618927415534000000,-75541613805279612000000,215274278190683496000000,-254523610383385438000000,117509177030434952000000,106397433352950486000000,-223906610383385438000000,190093740255590292000000,-92089819547670874000000,19505256322515534000000,0,0,0,0,5778106712291922320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111111111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111111111010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3576,3584),(2024,2032)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111111011W : Witness := #[(0,375953125913),(4,312023437043),(9,312023437043)]
def n101101111111111011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101111111111011W
theorem n101101111111111011V : n101101111111111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111111011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n101101111111111011B) n101101111111111011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-214319000000,857276000000,-1714552000000,2143190000000,-1714552000000,857276000000,-244936000000,30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,0,-91851000000,244936000000,-214319000000,61234000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n101101111111111011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1247931879089518543000,-5462606575873852000000,0,19106443143891062000000,-9553221571945531000000,0,0,-28659664715836593000000,76425772575564248000000,-66872551003618717000000,19106443143891062000000,0,0,0,0,4967675217411676120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101111111111011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101111111111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110111111111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3576,3584),(2016,2032)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111111101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111111111010T n101101111111111011T
theorem n10110111111111101V : n10110111111111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111111101B := by
  change _ ∧ n101101111111111010T.valid _ _ (n10110111111111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111111011T.valid _ _ (n10110111111111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111111111010B := by funext i; fin_cases i <;> rfl
  have R : n10110111111111101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111111111010V,n101101111111111011V⟩

def n1011011111111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3568,3584),(2016,2032)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111111111100T n10110111111111101T
theorem n1011011111111110V : n1011011111111110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111110B := by
  change _ ∧ n10110111111111100T.valid _ _ (n1011011111111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111111101T.valid _ _ (n1011011111111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111111111100B := by funext i; fin_cases i <;> rfl
  have R : n1011011111111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111111111100V,n10110111111111101V⟩

def n1011011111111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3568,3584),(2032,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111111W : Witness := #[(0,375788249973),(4,312105875013),(9,312105875013)]
def n1011011111111111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111111111W
theorem n1011011111111111V : n1011011111111111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111111111B) n1011011111111111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111111111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1245333317130763173000,-5455960674046362000000,0,19111491150546042000000,-9555745575273021000000,0,-9555745575273021000000,19111491150546042000000,-9555745575273021000000,0,0,0,0,0,0,4968987699141970920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111111111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3568,3584),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011111111110T n1011011111111111T
theorem n101101111111111V : n101101111111111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111111B := by
  change _ ∧ n1011011111111110T.valid _ _ (n101101111111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111111111T.valid _ _ (n101101111111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011111111110B := by funext i; fin_cases i <;> rfl
  have R : n101101111111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111111110V,n1011011111111111V⟩

end HTTrees.Section8.CertJ5R6
