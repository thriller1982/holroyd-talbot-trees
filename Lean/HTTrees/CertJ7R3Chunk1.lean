module

public import HTTrees.Section8ReplayMomentsFast

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n0B : GridBox (Fin System.j7.ncut) := fun i => (#[(0,2048),(0,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n0W : Witness := #[(0,270072992701),(12,729927007299)]
def n0T : GridCover (Fin System.j7.ncut) Witness := .leaf n0W
theorem n0V : n0T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n0B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n0B) n0W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[2993269887594234207034,11174087591225413210000,-22348175182473483000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[2993269887594234207034,11174087591225413210000,-22348175182473483000000,0,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n0W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n0W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(0,2048),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100W : Witness := #[(0,44838524277),(2,317176708950),(3,16089829831),(7,155473734235),(8,155473734235),(9,155473734235),(10,155473734235)]
def n100T : GridCover (Fin System.j7.ncut) Witness := .leaf n100W
theorem n100V : n100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n100B) n100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[93001414773646772010,-996065876287904019000,4950859976849155000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[585623734709373772010,-996065876287904019000,-4569418665296835000000,9520278642145990000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n100W 30616999999938766000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(0,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10100W : Witness := #[(0,107142857143),(12,892857142857)]
def n10100T : GridCover (Fin System.j7.ncut) Witness := .leaf n10100W
theorem n10100V : n10100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n10100B) n10100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1187447541073011916462,20502455357134678030000,-54673214285705538000000,27336607142852769000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1187447541073011916462,20502455357134678030000,-54673214285705538000000,27336607142852769000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,1024),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010W : Witness := #[(2,70555204712),(4,25517869999),(6,301308975096),(7,275791105097),(9,301308975096),(11,25517869999)]
def n101010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101010W
theorem n101010V : n101010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101010B) n101010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[351576281591722350000,-545629913448349198640,2941469328426687000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[351576281591722350000,-545629913448349198640,3722749954186070000000,-10006457516273615000000,9225176890514232000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101100W : Witness := #[(1,173308364912),(2,62770294596),(3,10677805337),(4,188310883789),(6,188310883789),(9,188310883789),(11,188310883789)]
def n10101100T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101100W
theorem n10101100V : n10101100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n10101100B) n10101100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[269410512961854557360,640612703227326692880,-3843676219322081000000,5765514328967813000000,0,0,0,0,0,0,0,0,0,0,0,1804101950893639360000],#[596332878964783557360,640612703227326692880,-9609190548289894000000,17296542986903439000000,-5765514328967813000000,0,0,0,0,0,0,0,0,0,0,1804101950893639360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(1024,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011010W : Witness := #[(0,42933999455),(2,469896949918),(12,487169050627)]
def n101011010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101011010W
theorem n101011010V : n101011010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101011010B) n101011010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0],#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101011010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101011010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1010110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,1536),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110110W : Witness := #[(2,116784769518),(3,1853789490),(4,14163618349),(6,289065940881),(7,274902322531),(9,289065940881),(11,14163618349)]
def n1010110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010110110W
theorem n1010110110V : n1010110110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1010110110B) n1010110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[148600248637529250000,-515474587464267911960,4009246791323939000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[205357721452859250000,-515474587464267911960,4442894294315272000000,-18134311326898487000000,26550995735860731000000,-8850331911953577000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010110110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010110110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101011011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011100W : Witness := #[(1,120517748326),(2,209219454581),(3,13801671517),(4,134542927532),(6,16253512083),(8,118289415449),(9,134542927532),(10,118289415449),(11,134542927532)]
def n101011011100T : GridCover (Fin System.j7.ncut) Witness := .leaf n101011011100W
theorem n101011011100V : n101011011100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101011011100B) n101011011100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[76750691024961148214,868278107096593646180,-5454596616390044000000,8736235403939699000000,-497633779445211000000,0,0,0,0,0,0,0,0,0,0,1254563246169028280000],#[499316467860950148214,868278107096593646180,-13195564461439321000000,24715804873483464000000,-9233869183384910000000,497633779445211000000,0,0,0,0,0,0,0,0,0,1254563246169028280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101011011100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101011011100W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1010110111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111010W : Witness := #[(0,34787073975),(2,373605738634),(3,14185999070),(7,114481996195),(8,114481996195),(9,114481996195),(10,114481996195),(12,119493203541)]
def n1010110111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010110111010W
theorem n1010110111010V : n1010110111010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1010110111010B) n1010110111010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[29390286760255715776,732951053123444816520,-6700502029004325000000,18446045199386467000000,-11128998373756873000000,3658523412814797000000,0,0,0,0,0,0,0,0,0,0],#[463723020286445715776,732951053123444816520,-10205597306506640000000,11435854644381837000000,13406668568759332000000,-13866952974696778000000,3505095277502315000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010110111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010110111010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10101101110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,1792),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110110W : Witness := #[(0,21276049150),(2,161373248897),(3,6288985737),(6,270353905405),(7,270353905405),(9,270353905405)]
def n10101101110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101101110110W
theorem n10101101110110V : n10101101110110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n10101101110110B) n10101101110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[77919085876871320000,-994034815121545049340,4940764761479449000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[270468962186600320000,-994034815121545049340,4940764761479449000000,-24832276565354655000000,49664553130709310000000,-33109702087139540000000,8277425521784885000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101101110110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101101110110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R3
