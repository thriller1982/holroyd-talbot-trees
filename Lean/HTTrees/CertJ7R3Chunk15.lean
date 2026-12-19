module

public import HTTrees.Section8ReplaySelectedBool

public import HTTrees.Section8ReplayMomentsFast

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(0,1024),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100110W : Witness := #[(0,281671055267),(5,128470368962),(7,179582236183),(8,51111867221),(9,51111867221),(10,179582236183),(16,128470368962)]
def n1100110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1100110W
theorem n1100110V : n1100110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1100110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1100110B) n1100110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,19383000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[421428843735317108178,-1350287224582320430000,3933377286509554000000,-5498269325214911000000,0,0,0,0,0,0,0,0,0,0,0,2045356188984968080000],#[421428843735317108178,-2915179263287677430000,7866754573019108000000,-9431646611724465000000,5498269325214911000000,0,0,0,0,0,0,0,0,0,0,2045356188984968080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1100110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1100110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(1024,2048),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001110W : Witness := #[(2,27057050377),(4,112040565199),(8,112040565199),(9,112040565199),(10,249620606409),(11,249620606409),(16,137580041210)]
def n11001110T : GridCover (Fin System.j7.ncut) Witness := .leaf n11001110W
theorem n11001110V : n11001110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n11001110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n11001110B) n11001110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,19383000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[589389369414465801294,2345574180694971195060,-10244574379729527000000,7642634106424353000000,0,0,0,0,0,0,0,0,0,0,0,2190389823297816400000],#[589389369414465801294,-1084771804002811804940,-6032286258002957000000,18715614197546489000000,-7642634106424353000000,0,0,0,0,0,0,0,0,0,0,2190389823297816400000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11001110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11001110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n110011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110011110W : Witness := #[(0,42933999455),(2,469896949918),(12,487169050627)]
def n110011110T : GridCover (Fin System.j7.ncut) Witness := .leaf n110011110W
theorem n110011110V : n110011110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n110011110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n110011110B) n110011110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0],#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110011110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110011110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1100111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100111110W : Witness := #[(0,218096235591),(2,104772536106),(5,114214905979),(7,169282807076),(8,55067901097),(9,55067901097),(10,169282807076),(16,114214905979)]
def n1100111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1100111110W
theorem n1100111110V : n1100111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1100111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1100111110B) n1100111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[16454080710719312216,2298899649277712580680,-8968946519006576000000,10490753329077129000000,-3496917776359043000000,0,0,0,0,0,0,0,0,0,0,1818397243706702360000],#[16454080710719312216,2298899649277712580680,-15713002230553972000000,32783604153362201000000,-20731726816983568000000,5182931704245892000000,0,0,0,0,0,0,0,0,0,1818397243706702360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1100111110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1100111110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1100111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100111111W : Witness := #[(0,330578238660),(5,195194546736),(7,139516333934),(10,139516333934),(14,55678212803),(16,139516333934)]
def n1100111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1100111111W
theorem n1100111111V : n1100111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1100111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1100111111B) n1100111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[259882244649224246542,3354680692366611860000,-10247843033504007000000,5976271437446729000000,0,0,0,0,0,0,0,0,0,0,0,3107661147472299080000],#[259882244649224246542,-54718990412290140000,-5133743509335654000000,14519414629561285000000,-5976271437446729000000,0,0,0,0,0,0,0,0,0,0,3107661147472299080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1100111111W 30617000000030617000000 122468000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1100111111W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11010B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(2048,4096),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11010W : Witness := #[(0,107142857143),(12,892857142857)]
def n11010T : GridCover (Fin System.j7.ncut) Witness := .leaf n11010W
theorem n11010V : n11010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n11010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n11010B) n11010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1187447541073011916462,20502455357134678030000,-54673214285705538000000,27336607142852769000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1187447541073011916462,20502455357134678030000,-54673214285705538000000,27336607142852769000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(0,1024),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101100W : Witness := #[(0,56137729534),(2,332314388186),(3,19531136188),(7,148004186523),(8,148004186523),(9,148004186523),(10,148004186523)]
def n1101100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101100W
theorem n1101100V : n1101100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1101100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1101100B) n1101100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[131837733025462766618,-1720647323695861626920,10174469623090762000000,-4531444178774691000000,0,0,0,0,0,0,0,0,0,0,0,0],#[729822529693458766618,-1720647323695861626920,-3419862913233311000000,9062888357549382000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n110110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(2048,3072),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110100W : Witness := #[(0,42933999455),(2,469896949918),(12,487169050627)]
def n110110100T : GridCover (Fin System.j7.ncut) Witness := .leaf n110110100W
theorem n110110100V : n110110100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n110110100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n110110100B) n110110100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0],#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n110110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n110110100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11011010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1024,1536),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011010100W : Witness := #[(0,44542027745),(2,346490421568),(3,13617300913),(7,148837562444),(8,148837562444),(9,148837562444),(10,148837562444)]
def n11011010100T : GridCover (Fin System.j7.ncut) Witness := .leaf n11011010100W
theorem n11011010100V : n11011010100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n11011010100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n11011010100B) n11011010100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[151790807772634814104,-1511678407488533032960,10608497237147456000000,-9113919298695896000000,4556959649347948000000,0,0,0,0,0,0,0,0,0,0,0],#[568711709825955814104,-1511678407488533032960,1494577938451560000000,-9113919298695896000000,22784798246739740000000,-9113919298695896000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11011010100W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11011010100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1101101010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101010100W : Witness := #[(0,36962053033),(2,384095821450),(3,15032877960),(7,103621270884),(8,103621270884),(9,103621270884),(10,103621270884),(12,149424164022)]
def n1101101010100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1101101010100W
theorem n1101101010100V : n1101101010100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1101101010100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1101101010100B) n1101101010100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[32233491256269247996,1049822920388800321000,-9712389204767074000000,27449517779169444000000,-18299678519446296000000,4574919629861574000000,0,0,0,0,0,0,0,0,0,0],#[492495115757589247996,1049822920388800321000,-12884961655422502000000,17931800427203160000000,7080901085797128000000,-11287942623415566000000,3172572450655428000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1101101010100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1101101010100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R3
